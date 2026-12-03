import Jacobson.CertificateStationarityCandidateFastGram.Family012.Data
import Jacobson.CertificateGramPackedEntrySemantics
import Jacobson.CertificatePackedGramPSD
import Jacobson.CertificateGramCompactRowLiteral
import Jacobson.CertificateGramBitColumnSlices
import Jacobson.CertificateGramBounds
import Jacobson.CertificateGramPackedEntryAssembly

noncomputable section

namespace Jacobson.Certificate.Stationarity.CandidateFastGram.Family012

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

def slice0 : WideRankVector := tile0.rankData
def slice8 : WideRankVector := tile8.rankData
def slice16 : WideRankVector := tile16.rankData
def slice24 : WideRankVector := tile24.rankData
def slice32 : WideRankVector := tile32.rankData
def slice40 : WideRankVector := tile40.rankData
def slice48 : WideRankVector := tile48.rankData
def slice56 : WideRankVector := tile56.rankData
def slice64 : WideRankVector := tile64.rankData
def slice72 : WideRankVector := tile72.rankData
def slice80 : WideRankVector := tile80.rankData
def slice88 : WideRankVector := tile88.rankData
def slice96 : WideRankVector := tile96.rankData
def slice104 : WideRankVector := tile104.rankData
def slice112 : WideRankVector := tile112.rankData
def slice120 : WideRankVector := tile120.rankData
def slice128 : WideRankVector := tile128.rankData
def slice136 : WideRankVector := tile136.rankData
def slice144 : WideRankVector := tile144.rankData
def slice152 : WideRankVector := tile152.rankData
def slice160 : WideRankVector := tile160.rankData
def slice168 : WideRankVector := tile168.rankData

def table : SliceTable := [(8, slice0), (8, slice8), (8, slice16), (8, slice24), (8, slice32), (8, slice40), (8, slice48), (8, slice56), (8, slice64), (8, slice72), (8, slice80), (8, slice88), (8, slice96), (8, slice104), (8, slice112), (8, slice120), (8, slice128), (8, slice136), (8, slice144), (8, slice152), (8, slice160), (8, slice168)]

def coefficients : List Int := table.coefficients (2^67) 176

theorem entry_eq (i j : Fin 176) :
    coefficients[176*j.val+i.val]?.getD 0 = entry i.val j.val := by
  rw [coefficients, entry, SliceTable.getDigit_eq, ← SliceTable.getBitDigit_eq, packedTileDigit_eq] <;> rfl

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

/- ('candidate', 12), dimension 176. -/
def base : Nat := 2 ^ 67
private def sourceMask : Nat := 0xfffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff000000000fffffffe000000001fffffffc000000003fffffff8000000007fffffff
private theorem sourceMask_exact : sourceMask = laneMask 67 31 176 := by decide +kernel

private def source0 : List WideRankVector :=
  gramRows% 67 "1:0,0,1235,-1235,0,-4025,4025,0,0,23617,-23617,0,0,9767,-9767,0,3355,-3355,0,0,11670,-11670,-23015,10942,16437,-157,-1871,-4638,5129,-5846,3274,12062,-1050,3597,-13448,23262,-30625,11838,7820,-16968,-8029,14639,-6068,5405,23015,-10942,157,-16437,1871,-5129,4638,5846,-3274,1050,-12062,-3597,13448,30625,-23262,-11838,16968,-7820,8029,-14639,-5405,6068,0,0,7819,-7819,0,3552,-3552,0,0,25858,-25858,0,0,13337,-13337,0,9208,-9208,0,0,8754,-8754,0,0,14542,-14542,0,2226,-2226,0,0,6651,-6651,0,0,9038,-9038,0,-2803,2803,0,0,-13441,13441,1827,-8081,3891,-7158,-109,-7976,16236,-219,1442,-2267,-6496,27192,1101,28053,-18385,1939,-17565,-23536,-13821,3263,-6046,-71,-1827,8081,7158,-3891,109,-16236,7976,219,-1442,6496,2267,-27192,-1101,18385,-28053,-1939,23536,17565,13821,-3263,71,6046,0,0,294,-294,0,-9459,9459,0,0,3896,-3896,0,0,3543,-3543,0,-32351,32351,0,0,4874,-4874;1:11477,13535,-3291,-3291,5542,-6046,-6046,2071,10502,-7550,-7550,693,-23556,14787,14787,-1496,-16867,-16867,-3982,-25982,27440,27440,5727,5067,-7523,7015,40,1901,-4884,-2580,-2653,1815,6425,-15526,9615,12815,6191,-4703,-11869,-5396,3823,1808,16896,-18917,5727,5067,7015,-7523,40,-4884,1901,-2580,-2653,6425,1815,-15526,9615,6191,12815,-4703,-5396,-11869,3823,1808,-18917,16896,13218,29906,-12169,-12169,20744,-12834,-12834,-9838,-22537,17413,17413,-12332,40140,-7721,-7721,27602,4530,4530,-32117,-5797,-9703,-9703,9545,14487,-13593,-13593,61776,-11178,-11178,20381,9414,-27632,-27632,8148,2707,-13765,-13765,16453,-10946,-10946,-6406,22577,8159,8159,12203,-17041,-25105,23535,15476,15535,-6241,5190,-18916,3492,3143,-12403,7451,-531,-4797,5743,-1603,-3913,-1193,-178,-104,5865,12203,-17041,23535,-25105,15476,-6241,15535,5190,-18916,3143,3492,-12403,7451,-4797,-531,5743,-3913,-1603,-1193,-178,5865,-104,-17142,-23802,7074,7074,-2779,8064,8064,2599,-5366,9924,9924,18940,-13289,-2777,-2777,16032,4631,4631,-17550,-25528,8028,8028;1:0,0,-6530,6530,0,23087,-23087,0,0,-20216,20216,0,0,-5420,5420,0,17334,-17334,0,0,10258,-10258,23422,26674,-47,18381,14846,-14408,-47308,-13660,-36875,-9853,15506,17448,37248,11395,-5958,-9421,-13623,-13405,27839,-37104,-37240,-8679,-23422,-26674,-18381,47,-14846,47308,14408,13660,36875,-15506,9853,-17448,-37248,5958,-11395,9421,13405,13623,-27839,37104,8679,37240,0,0,44813,-44813,0,3546,-3546,0,0,22183,-22183,0,0,20879,-20879,0,-7221,7221,0,0,2906,-2906,0,0,8123,-8123,0,-13054,13054,0,0,4550,-4550,0,0,-5941,5941,0,-26516,26516,0,0,-10091,10091,14768,-7373,-9072,-9927,18849,10676,-3227,-16240,4143,-14560,-718,-17952,4318,-1170,4141,11678,-463,16716,5921,-6011,4196,11668,-14768,7373,9927,9072,-18849,3227,-10676,16240,-4143,718,14560,17952,-4318,-4141,1170,-11678,-16716,463,-5921,6011,-11668,-4196,0,0,-31432,31432,0,20710,-20710,0,0,23452,-23452,0,0,-1207,1207,0,-43132,43132,0,0,-4375,4375;1:0,0,66508269,-66508269,0,54496780,-54496780,0,0,-130727056,130727056,0,0,31580796,-31580796,0,-292600999,292600999,0,0,-79540260,79540260,55977863,-161314173,226069317,-119343329,67666741,264593039,-128665378,-39000567,-60872432,-93298491,53668425,5316258,50417381,66798412,-136396044,77579542,-22463005,-31644483,-19770604,-28174801,-51898630,-552358,-55977863,161314173,119343329,-226069317,-67666741,128665378,-264593039,39000567,60872432,-53668425,93298491,-5316258,-50417381,136396044,-66798412,-77579542,31644483,22463005,19770604,28174801,552358,51898630,0,0,-91559814,91559814,0,-102702754,102702754,0,0,-83955578,83955578,0,0,20449765,-20449765,0,72233816,-72233816,0,0,-380334,380334,0,0,109339185,-109339185,0,-22389253,22389253,0,0,28651623,-28651623,0,0,97342230,-97342230,0,80149055,-80149055,0,0,-44525150,44525150,-35316785,-51146620,-38629397,95080580,-66563313,-62993750,113958956,1439513,-21005654,7031175,15557328,25128040,-133136698,11589924,29388989,69208945,-83355704,129681005,-34225551,20470360,94749925,-154422830,35316785,51146620,-95080580,38629397,66563313,-113958956,62993750,-1439513,21005654,-15557328,-7031175,-25128040,133136698,-29388989,-11589924,-69208945,-129681005,83355704,34225551,-20470360,154422830,-94749925,0,0,21932847,-21932847,0,104475320,-104475320,0,0,82080782,-82080782,0,0,-102111838,102111838,0,-18743239,18743239,0,0,15608155,-15608155;1:386778418,-328778415,350828239,350828239,-252134751,-243557022,-243557022,110112582,119669036,-89780729,-89780729,120695612,-207111030,-105933374,-105933374,265472128,26375546,26375546,20323601,-9463384,-2106057,-2106057,129469301,-63181948,-138316552,112236798,42557733,5858514,-66397952,-89484292,-8912003,42358875,-15571230,-1489871,-44467937,-22762005,208578500,15135683,-43932279,236777766,30600481,9453706,62622486,-262515268,129469301,-63181948,112236798,-138316552,42557733,-66397952,5858514,-89484292,-8912003,-15571230,42358875,-1489871,-44467937,208578500,-22762005,15135683,236777766,-43932279,30600481,9453706,-262515268,62622486,-25950508,71285062,10726430,10726430,-142615069,85671012,85671012,-89252372,-10008962,10207804,10207804,71580457,121320842,-185177778,-185177778,-66615104,-41655486,-41655486,403843936,-24048503,-20758627,-20758627,112934801,51253362,57041715,57041715,101574860,42978778,42978778,64778427,-223630905,-96563588,-96563588,-270580399,462736612,175497120,175497120,-149819666,-72561382,-72561382,51521263,-251441625,-32267039,-32267039,10142962,37342879,-130375878,250372791,-81839786,14682857,88081926,-108456186,-127206029,91950856,-61169463,117480027,144428962,-84306097,46301439,-30304367,-87790390,-68207215,-100020355,76430442,18032842,-89877437,10142962,37342879,250372791,-130375878,-81839786,88081926,14682857,-108456186,-127206029,-61169463,91950856,117480027,144428962,46301439,-84306097,-30304367,-68207215,-87790390,-100020355,76430442,-89877437,18032842,71886099,-34311203,-135184143,-135184143,-287904823,86600931,86600931,67730433,201753832,27440134,27440134,-265625043,147636153,-18870503,-18870503,-139052659,-41937755,-41937755,152207777,385700982,-73695177,-73695177;1:-186230499,-21348886,158030219,158030219,-330104419,54196891,54196891,136013411,-339112748,204164050,204164050,-221313272,121763930,-454786963,-454786963,-30497306,170213155,170213155,-21234616,179750216,349654332,349654332,-145627289,-11146933,34772926,-34454187,132520563,-84949836,-17623363,189887350,-91890153,41158490,60655271,-159772177,-402068999,50236000,20566302,339617392,9918826,-18200531,208956763,-47616341,-197750451,152408009,-145627289,-11146933,-34454187,34772926,132520563,-17623363,-84949836,189887350,-91890153,60655271,41158490,-159772177,-402068999,20566302,50236000,339617392,-18200531,9918826,208956763,-47616341,152408009,-197750451,-104437435,-17213130,-8458908,-8458908,-83667391,28651806,28651806,-133207225,162012861,104309788,104309788,-169194121,-204122148,44318167,44318167,-46105797,-17682152,-17682152,-61644596,173673450,174588311,174588311,276511038,-115071302,-27414031,-27414031,202653503,125303047,125303047,111954236,-178294972,-193812017,-193812017,-93968514,52992438,144327994,144327994,-441821103,-45088257,-45088257,36450029,24402807,150526106,150526106,71947965,66430558,6371672,23522109,55793495,23257282,43295575,15253346,-59304195,-199601924,120073219,-151781042,209334704,107539235,35418919,-130728711,61400675,-14712516,-75572310,-69259526,-37274185,16563605,71947965,66430558,23522109,6371672,55793495,43295575,23257282,15253346,-59304195,120073219,-199601924,-151781042,209334704,35418919,107539235,-130728711,-14712516,61400675,-75572310,-69259526,16563605,-37274185,-29060196,-274223634,233660624,233660624,-263154569,204481265,204481265,-35312881,-395896321,91871311,91871311,292122594,108516763,70970106,70970106,1488029,-18428004,-18428004,83030686,-336010231,-85641579,-85641579;1:-9784868,156824011,51495865,51495865,520619726,-93664336,-93664336,64177734,564664349,-590645706,-590645706,-68168772,275518406,-241771139,-241771139,74473969,83650957,83650957,337027173,57247670,-85194578,-85194578,22583934,-81778944,-52819342,-84808306,64018263,22307220,158444298,-33533154,179220021,-60234388,-184860828,215921435,19182047,-95063841,-3369193,120329758,12418296,288143263,-25736934,55681321,-147550856,-154541872,22583934,-81778944,-84808306,-52819342,64018263,158444298,22307220,-33533154,179220021,-184860828,-60234388,215921435,19182047,-3369193,-95063841,120329758,288143263,12418296,-25736934,55681321,-154541872,-147550856,-231643894,-175603034,116989070,116989070,-86955937,12522141,12522141,-88993752,363908523,103761474,103761474,-282537809,-92700506,360838068,360838068,-150857389,-30110308,-30110308,-653618261,300196076,82999116,82999116,100670107,294118863,-41982291,-41982291,-1482557,-37406639,-37406639,513163821,-200460461,-226828845,-226828845,-62182009,-31419072,-383512879,-383512879,-366445645,305662386,305662386,692986884,288733456,-294699347,-294699347,-206558949,11379973,-63533532,147930873,-98376658,159124636,55987278,-29167465,-60921137,191596616,-115749641,239170253,-159324101,-175450059,71238801,26284485,27643405,7629837,40872242,31156589,-81391469,-197438932,-206558949,11379973,147930873,-63533532,-98376658,55987278,159124636,-29167465,-60921137,-115749641,191596616,239170253,-159324101,71238801,-175450059,26284485,7629837,27643405,40872242,31156589,-197438932,-81391469,-254534519,-72159843,113434641,113434641,203099961,150095073,150095073,-667492041,-155535316,195145294,195145294,335503373,160662545,-207092443,-207092443,-489782966,-29348029,-29348029,65924048,21828897,191901890,191901890;1:0,0,-28573601,28573601,0,-70165077,70165077,0,0,-238125827,238125827,0,0,-305011492,305011492,0,247902852,-247902852,0,0,50267508,-50267508,-173586083,373989538,-175692784,130207197,213057603,110687681,-41207126,-84208291,-180223914,-225108455,102031341,53902617,368212416,-106271112,98880242,210431400,222660306,-316255245,-175923933,290936375,143187229,-264098835,173586083,-373989538,-130207197,175692784,-213057603,41207126,-110687681,84208291,180223914,-102031341,225108455,-53902617,-368212416,-98880242,106271112,-210431400,316255245,-222660306,175923933,-290936375,264098835,-143187229,0,0,-557609352,557609352,0,51977333,-51977333,0,0,-134121150,134121150,0,0,118663892,-118663892,0,639062053,-639062053,0,0,-9038545,9038545,0,0,-221751163,221751163,0,-458128146,458128146,0,0,-197868251,197868251,0,0,-115068105,115068105,0,34852581,-34852581,0,0,67153719,-67153719,645922,81728615,275939660,-300835817,-261581104,-347236409,268083230,208094032,24602596,229899,77698624,-71640492,4919347,-101440762,328030000,90614126,-206278105,52278217,170043837,-8757568,16971071,26650757,-645922,-81728615,300835817,-275939660,261581104,-268083230,347236409,-208094032,-24602596,-77698624,-229899,71640492,-4919347,-328030000,101440762,-90614126,-52278217,206278105,-170043837,8757568,-26650757,-16971071,0,0,285985629,-285985629,0,42169751,-42169751,0,0,-390050190,390050190,0,0,188642810,-188642810,0,-518112804,518112804,0,0,-640656280,640656280;1:0,0,129502169,-129502169,0,-175719372,175719372,0,0,841689808,-841689808,0,0,66249506,-66249506,0,-79277653,79277653,0,0,336195279,-336195279,315542792,-91778195,2137632,-173110043,168690612,300592223,-148717082,71324606,909473,-133567492,-296182446,-142756737,-180793791,530096173,-239041284,-379972333,209529262,-148264907,248307763,56140769,120504695,403868475,-315542792,91778195,173110043,-2137632,-168690612,148717082,-300592223,-71324606,-909473,296182446,133567492,142756737,180793791,239041284,-530096173,379972333,148264907,-209529262,-248307763,-56140769,-403868475,-120504695,0,0,120488351,-120488351,0,152010092,-152010092,0,0,184095134,-184095134,0,0,63186435,-63186435,0,367920922,-367920922,0,0,50965214,-50965214,0,0,-69817866,69817866,0,35823558,-35823558,0,0,-93748551,93748551,0,0,-286569186,286569186,0,-30535010,30535010,0,0,-39163817,39163817,187546698,80491006,16168095,-360950453,113165530,-215043470,136000163,155813609,157168325,-12448775,-156789748,-595932469,-516552816,-145721980,611722343,265115278,134763860,497311398,153591452,6329441,29838186,119865103,-187546698,-80491006,360950453,-16168095,-113165530,-136000163,215043470,-155813609,-157168325,156789748,12448775,595932469,516552816,-611722343,145721980,-265115278,-497311398,-134763860,-153591452,-6329441,-119865103,-29838186,0,0,-234546053,234546053,0,-675076489,675076489,0,0,-45468362,45468362,0,0,144669604,-144669604,0,249126390,-249126390,0,0,67579841,-67579841;1:0,0,178721135,-178721135,0,6799972,-6799972,0,0,52274683,-52274683,0,0,231661009,-231661009,0,-404187706,404187706,0,0,-275517170,275517170,-326944863,332032472,-324773098,-86154935,88007316,-199372412,-282154237,120130721,46035949,63071253,-65546337,310981136,-508987353,-274219787,-180883636,-402985290,367946331,517327554,-375126797,-283779647,-41407263,143931676,326944863,-332032472,86154935,324773098,-88007316,282154237,199372412,-120130721,-46035949,65546337,-63071253,-310981136,508987353,180883636,274219787,402985290,-517327554,-367946331,375126797,283779647,-143931676,41407263,0,0,-111549352,111549352,0,-437021644,437021644,0,0,-330275590,330275590,0,0,-567361529,567361529,0,9847137,-9847137,0,0,-565216184,565216184,0,0,29398308,-29398308,0,-223062972,223062972,0,0,583523042,-583523042,0,0,-395701269,395701269,0,-569023135,569023135,0,0,-5796615,5796615,146544693,3460946,-500845502,699050339,107420701,-94738537,96079371,-631453878,-344663011,290892164,48225319,451798153,37271540,-333269139,227250700,293332415,-494314700,166540035,-94996652,-58270137,-45205884,192278656,-146544693,-3460946,-699050339,500845502,-107420701,-96079371,94738537,631453878,344663011,-48225319,-290892164,-451798153,-37271540,-227250700,333269139,-293332415,-166540035,494314700,94996652,58270137,-192278656,45205884,0,0,-698946877,698946877,0,-865184644,865184644,0,0,-475289614,475289614,0,0,-357467462,357467462,0,-592851601,592851601,0,0,-659825322,659825322;1:31605128,923907405,236335622,236335622,318935671,-422716174,-422716174,48132035,-838537974,271424975,271424975,-38559010,1028154157,-275550209,-275550209,-364977171,-116543169,-116543169,18303279,-305214650,361061362,361061362,-97912439,339250929,119968001,-151678212,53391690,199775054,-103090417,104375993,29687760,96182427,171080871,73483979,801040753,180314310,-462211365,-329374671,-118144559,-281885546,251191757,-186602563,230094557,479545013,-97912439,339250929,-151678212,119968001,53391690,-103090417,199775054,104375993,29687760,171080871,96182427,73483979,801040753,-462211365,180314310,-329374671,-281885546,-118144559,251191757,-186602563,479545013,230094557,30238265,694280381,-269332336,-269332336,329420978,-29185595,-29185595,-31207551,212082333,138949654,138949654,-460281666,710258471,-148779960,-148779960,90384628,36642604,36642604,323589270,464922403,-103990266,-103990266,-525970238,1168822385,-280997053,-280997053,-19659471,347841821,347841821,-146021620,226576436,-16187969,-16187969,-138458663,826988802,46133769,46133769,-319029797,31522602,31522602,-111974084,180395850,-35952525,-35952525,-212667119,683878288,-45046592,-518244757,-263008350,698523380,501986027,164383346,-87334624,58978403,-208938554,150029587,234267342,238580301,-56711499,-137336812,96871976,167153255,-46203604,185667309,-75424038,-65874573,-212667119,683878288,-518244757,-45046592,-263008350,501986027,698523380,164383346,-87334624,-208938554,58978403,150029587,234267342,-56711499,238580301,-137336812,167153255,96871976,-46203604,185667309,-65874573,-75424038,-90980990,948394573,-320935638,-320935638,-155348573,462713481,462713481,-100237344,-129786284,-66576310,-66576310,-46659603,425182330,-24101015,-24101015,-478550464,31862118,31862118,44730786,619954912,24545042,24545042;1:0,0,1801617,-1801617,0,-107927899,107927899,0,0,79481121,-79481121,0,0,-74939409,74939409,0,-354854338,354854338,0,0,631685124,-631685124,-756342949,-46131878,269451954,-102855211,302987207,161884762,-370015107,91124022,-170718338,-33939081,107307342,-1441149492,-553675549,155112052,906021134,46778962,274351523,578030316,-215811270,8747691,2291512,-248049629,756342949,46131878,102855211,-269451954,-302987207,370015107,-161884762,-91124022,170718338,-107307342,33939081,1441149492,553675549,-906021134,-155112052,-46778962,-578030316,-274351523,215811270,-8747691,248049629,-2291512,0,0,65832555,-65832555,0,-260141398,260141398,0,0,-156119052,156119052,0,0,-202178565,202178565,0,-1140856846,1140856846,0,0,-204959868,204959868,0,0,-146132422,146132422,0,-382725299,382725299,0,0,402973881,-402973881,0,0,-304385315,304385315,0,-590467434,590467434,0,0,-4381229,4381229,-836428218,-130438340,594877458,-158296450,-111847137,311965563,-180489598,238236682,399155458,-52299449,-181354582,-597040418,-275404522,341638783,240283427,-141578236,-131590635,366095846,46923951,60153606,-190390151,-72071750,836428218,130438340,158296450,-594877458,111847137,180489598,-311965563,-238236682,-399155458,181354582,52299449,597040418,275404522,-240283427,-341638783,141578236,-366095846,131590635,-46923951,-60153606,72071750,190390151,0,0,681821601,-681821601,0,-34156118,34156118,0,0,519001541,-519001541,0,0,174826012,-174826012,0,-1185372649,1185372649,0,0,270994758,-270994758;1:-710056511,324969678,519681395,519681395,538527508,-143268788,-143268788,53763457,391730834,-87213326,-87213326,-1037839277,1216109001,859281821,859281821,788525957,-437615650,-437615650,41396918,-114527159,-110381870,-110381870,54422272,33531930,208589079,303694056,193737884,160755209,94748423,65704777,137558881,185694586,2182293,-941704366,213105320,297943158,715436642,795114286,-109077951,182057359,134786118,-203332134,5668734,-94624660,54422272,33531930,303694056,208589079,193737884,94748423,160755209,65704777,137558881,2182293,185694586,-941704366,213105320,715436642,297943158,795114286,182057359,-109077951,134786118,-203332134,-94624660,5668734,-1157801751,1231906681,708258374,708258374,357979403,125850649,125850649,157872660,311120161,-210057570,-210057570,-996305773,203030428,194451866,194451866,1372567155,76959853,76959853,129762012,-166450806,138835142,138835142,-180383068,-58745060,829991214,829991214,-158929663,-135019357,-135019357,-163156759,274376246,58498709,58498709,78387306,43002740,401599042,401599042,-68559999,303598445,303598445,-151270133,-87473317,-343444,-343444,236740093,-126824912,609927650,316266735,38541487,-22893972,-188014013,-62012507,593223510,68395250,19902008,200395097,150144993,244632608,259332855,112344635,152025617,212295079,-37745532,220708920,-20492525,34629696,236740093,-126824912,316266735,609927650,38541487,-188014013,-22893972,-62012507,593223510,19902008,68395250,200395097,150144993,259332855,244632608,112344635,212295079,152025617,-37745532,220708920,34629696,-20492525,279742655,-121252102,534532479,534532479,81338599,-106099195,-106099195,-83082105,406266047,-149143059,-149143059,-127909298,277958839,427815270,427815270,79622030,75944152,75944152,-78085344,256917436,-69973255,-69973255"
private theorem source0_bounds : source0.all (WideRankVector.packedCheck sourceMask) = true := by
  decide +kernel

def rows : List WideRankVector := source0

theorem bounds :
    rows.all (WideRankVector.checkBounds base 176 2147483648) = true := by
  apply WideRankVector.list_checkBounds_of_packed 67 31 176 sourceMask
    (by decide) sourceMask_exact rows
  simp only [rows, List.all_append, Bool.and_self,
    source0_bounds]

theorem enough :
    WideRankVector.rowsBound 2147483648 rows + (73786976294838206464:Int) < (base:Int) := by decide +kernel

def claimMask1408 : Nat := 0x7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff7fffffffffffffffeffffffffffffffffdffffffffffffffffbffffffffffffffff
theorem claimMask1408_exact : claimMask1408 = laneMask 67 66 1408 := by decide +kernel

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice0_bound : slice0.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice0 (by decide +kernel)
private theorem slice0_sum :
    WideRankVector.sliceSum base 176 0 8 rows = slice0.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 0 8 rows =
    slice0.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice0 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 0 8) =
      (slice0.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 0 8 rows slice0
    (by decide) (by decide) bounds slice0_bound enough slice0_sum

private theorem slice8_bound : slice8.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice8 (by decide +kernel)
private theorem slice8_sum :
    WideRankVector.sliceSum base 176 8 8 rows = slice8.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 8 8 rows =
    slice8.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice8 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 8 8) =
      (slice8.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 8 8 rows slice8
    (by decide) (by decide) bounds slice8_bound enough slice8_sum

private theorem slice16_bound : slice16.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice16 (by decide +kernel)
private theorem slice16_sum :
    WideRankVector.sliceSum base 176 16 8 rows = slice16.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 16 8 rows =
    slice16.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice16 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 16 8) =
      (slice16.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 16 8 rows slice16
    (by decide) (by decide) bounds slice16_bound enough slice16_sum

private theorem slice24_bound : slice24.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice24 (by decide +kernel)
private theorem slice24_sum :
    WideRankVector.sliceSum base 176 24 8 rows = slice24.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 24 8 rows =
    slice24.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice24 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 24 8) =
      (slice24.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 24 8 rows slice24
    (by decide) (by decide) bounds slice24_bound enough slice24_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice32_bound : slice32.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice32 (by decide +kernel)
private theorem slice32_sum :
    WideRankVector.sliceSum base 176 32 8 rows = slice32.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 32 8 rows =
    slice32.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice32 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 32 8) =
      (slice32.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 32 8 rows slice32
    (by decide) (by decide) bounds slice32_bound enough slice32_sum

private theorem slice40_bound : slice40.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice40 (by decide +kernel)
private theorem slice40_sum :
    WideRankVector.sliceSum base 176 40 8 rows = slice40.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 40 8 rows =
    slice40.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice40 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 40 8) =
      (slice40.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 40 8 rows slice40
    (by decide) (by decide) bounds slice40_bound enough slice40_sum

private theorem slice48_bound : slice48.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice48 (by decide +kernel)
private theorem slice48_sum :
    WideRankVector.sliceSum base 176 48 8 rows = slice48.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 48 8 rows =
    slice48.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice48 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 48 8) =
      (slice48.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 48 8 rows slice48
    (by decide) (by decide) bounds slice48_bound enough slice48_sum

private theorem slice56_bound : slice56.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice56 (by decide +kernel)
private theorem slice56_sum :
    WideRankVector.sliceSum base 176 56 8 rows = slice56.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 56 8 rows =
    slice56.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice56 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 56 8) =
      (slice56.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 56 8 rows slice56
    (by decide) (by decide) bounds slice56_bound enough slice56_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice64_bound : slice64.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice64 (by decide +kernel)
private theorem slice64_sum :
    WideRankVector.sliceSum base 176 64 8 rows = slice64.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 64 8 rows =
    slice64.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice64 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 64 8) =
      (slice64.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 64 8 rows slice64
    (by decide) (by decide) bounds slice64_bound enough slice64_sum

private theorem slice72_bound : slice72.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice72 (by decide +kernel)
private theorem slice72_sum :
    WideRankVector.sliceSum base 176 72 8 rows = slice72.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 72 8 rows =
    slice72.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice72 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 72 8) =
      (slice72.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 72 8 rows slice72
    (by decide) (by decide) bounds slice72_bound enough slice72_sum

private theorem slice80_bound : slice80.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice80 (by decide +kernel)
private theorem slice80_sum :
    WideRankVector.sliceSum base 176 80 8 rows = slice80.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 80 8 rows =
    slice80.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice80 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 80 8) =
      (slice80.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 80 8 rows slice80
    (by decide) (by decide) bounds slice80_bound enough slice80_sum

private theorem slice88_bound : slice88.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice88 (by decide +kernel)
private theorem slice88_sum :
    WideRankVector.sliceSum base 176 88 8 rows = slice88.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 88 8 rows =
    slice88.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice88 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 88 8) =
      (slice88.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 88 8 rows slice88
    (by decide) (by decide) bounds slice88_bound enough slice88_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice96_bound : slice96.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice96 (by decide +kernel)
private theorem slice96_sum :
    WideRankVector.sliceSum base 176 96 8 rows = slice96.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 96 8 rows =
    slice96.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice96 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 96 8) =
      (slice96.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 96 8 rows slice96
    (by decide) (by decide) bounds slice96_bound enough slice96_sum

private theorem slice104_bound : slice104.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice104 (by decide +kernel)
private theorem slice104_sum :
    WideRankVector.sliceSum base 176 104 8 rows = slice104.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 104 8 rows =
    slice104.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice104 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 104 8) =
      (slice104.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 104 8 rows slice104
    (by decide) (by decide) bounds slice104_bound enough slice104_sum

private theorem slice112_bound : slice112.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice112 (by decide +kernel)
private theorem slice112_sum :
    WideRankVector.sliceSum base 176 112 8 rows = slice112.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 112 8 rows =
    slice112.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice112 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 112 8) =
      (slice112.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 112 8 rows slice112
    (by decide) (by decide) bounds slice112_bound enough slice112_sum

private theorem slice120_bound : slice120.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice120 (by decide +kernel)
private theorem slice120_sum :
    WideRankVector.sliceSum base 176 120 8 rows = slice120.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 120 8 rows =
    slice120.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice120 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 120 8) =
      (slice120.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 120 8 rows slice120
    (by decide) (by decide) bounds slice120_bound enough slice120_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice128_bound : slice128.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice128 (by decide +kernel)
private theorem slice128_sum :
    WideRankVector.sliceSum base 176 128 8 rows = slice128.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 128 8 rows =
    slice128.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice128 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 128 8) =
      (slice128.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 128 8 rows slice128
    (by decide) (by decide) bounds slice128_bound enough slice128_sum

private theorem slice136_bound : slice136.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice136 (by decide +kernel)
private theorem slice136_sum :
    WideRankVector.sliceSum base 176 136 8 rows = slice136.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 136 8 rows =
    slice136.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice136 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 136 8) =
      (slice136.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 136 8 rows slice136
    (by decide) (by decide) bounds slice136_bound enough slice136_sum

private theorem slice144_bound : slice144.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice144 (by decide +kernel)
private theorem slice144_sum :
    WideRankVector.sliceSum base 176 144 8 rows = slice144.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 144 8 rows =
    slice144.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice144 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 144 8) =
      (slice144.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 144 8 rows slice144
    (by decide) (by decide) bounds slice144_bound enough slice144_sum

private theorem slice152_bound : slice152.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice152 (by decide +kernel)
private theorem slice152_sum :
    WideRankVector.sliceSum base 176 152 8 rows = slice152.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 152 8 rows =
    slice152.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice152 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 152 8) =
      (slice152.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 152 8 rows slice152
    (by decide) (by decide) bounds slice152_bound enough slice152_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

private theorem slice160_bound : slice160.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice160 (by decide +kernel)
private theorem slice160_sum :
    WideRankVector.sliceSum base 176 160 8 rows = slice160.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 160 8 rows =
    slice160.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice160 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 160 8) =
      (slice160.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 160 8 rows slice160
    (by decide) (by decide) bounds slice160_bound enough slice160_sum

private theorem slice168_bound : slice168.checkBounds base 1408 73786976294838206464 = true :=
  WideRankVector.checkBounds_of_packed 67 66 1408 claimMask1408
    (by decide) claimMask1408_exact slice168 (by decide +kernel)
private theorem slice168_sum :
    WideRankVector.sliceSum base 176 168 8 rows = slice168.leftPacked base 1408 := by
  change WideRankVector.sliceSum (2 ^ 67) 176 168 8 rows =
    slice168.leftPacked (2 ^ 67) 1408
  rw [← WideRankVector.bitSliceSum_eq, ← WideRankVector.bitLeftPacked_eq,
    ← WideRankVector.bitColumnsPacked_eq]
  decide +kernel
theorem checkedSlice168 :
    sumCoefficients 1408 (rows.map fun row => (row.decode base 176).slice 168 8) =
      (slice168.decode base 1408).vector :=
  WideRankVector.slice_sound_encoded base 176 2147483648 73786976294838206464 168 8 rows slice168
    (by decide) (by decide) bounds slice168_bound enough slice168_sum

open PackedGram

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
set_option exponentiation.threshold 2000000

theorem checked : CheckedTiles base 176 rows 0 176 table := by
  unfold table
  refine CheckedTiles.cons (offset := 0) (width := 8) (count := 168)
    checkedSlice0 ?_
  refine CheckedTiles.cons (offset := 8) (width := 8) (count := 160)
    checkedSlice8 ?_
  refine CheckedTiles.cons (offset := 16) (width := 8) (count := 152)
    checkedSlice16 ?_
  refine CheckedTiles.cons (offset := 24) (width := 8) (count := 144)
    checkedSlice24 ?_
  refine CheckedTiles.cons (offset := 32) (width := 8) (count := 136)
    checkedSlice32 ?_
  refine CheckedTiles.cons (offset := 40) (width := 8) (count := 128)
    checkedSlice40 ?_
  refine CheckedTiles.cons (offset := 48) (width := 8) (count := 120)
    checkedSlice48 ?_
  refine CheckedTiles.cons (offset := 56) (width := 8) (count := 112)
    checkedSlice56 ?_
  refine CheckedTiles.cons (offset := 64) (width := 8) (count := 104)
    checkedSlice64 ?_
  refine CheckedTiles.cons (offset := 72) (width := 8) (count := 96)
    checkedSlice72 ?_
  refine CheckedTiles.cons (offset := 80) (width := 8) (count := 88)
    checkedSlice80 ?_
  refine CheckedTiles.cons (offset := 88) (width := 8) (count := 80)
    checkedSlice88 ?_
  refine CheckedTiles.cons (offset := 96) (width := 8) (count := 72)
    checkedSlice96 ?_
  refine CheckedTiles.cons (offset := 104) (width := 8) (count := 64)
    checkedSlice104 ?_
  refine CheckedTiles.cons (offset := 112) (width := 8) (count := 56)
    checkedSlice112 ?_
  refine CheckedTiles.cons (offset := 120) (width := 8) (count := 48)
    checkedSlice120 ?_
  refine CheckedTiles.cons (offset := 128) (width := 8) (count := 40)
    checkedSlice128 ?_
  refine CheckedTiles.cons (offset := 136) (width := 8) (count := 32)
    checkedSlice136 ?_
  refine CheckedTiles.cons (offset := 144) (width := 8) (count := 24)
    checkedSlice144 ?_
  refine CheckedTiles.cons (offset := 152) (width := 8) (count := 16)
    checkedSlice152 ?_
  refine CheckedTiles.cons (offset := 160) (width := 8) (count := 8)
    checkedSlice160 ?_
  refine CheckedTiles.cons (offset := 168) (width := 8) (count := 0)
    checkedSlice168 ?_
  exact CheckedTiles.nil 176

theorem residual_nonnegative (v : Fin 176 → ℝ) :
    0 ≤ matrixValue 176 coefficients v :=
  checked.nonnegative v

#print axioms residual_nonnegative

end Jacobson.Certificate.Stationarity.CandidateFastGram.Family012

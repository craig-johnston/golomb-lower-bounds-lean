import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96377 : Forces 13 101 10 [3,1,0,0,0,0,7,0,5,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step96378 : Forces 13 101 10 [3,1,9,0,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step161305 : Forces 13 101 11 [3,1,0,9,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step161306 : Forces 13 101 11 [3,1,10,9,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e4cf1ca40a51852882942),(833,p 0x3252924c941c79a2948)] ?_
  decide +kernel

theorem step246383 : Forces 13 101 12 [3,1,0,9,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246384 : Forces 13 101 12 [3,1,11,9,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step342565 : Forces 13 101 13 [3,1,0,9,10,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342566 : Forces 13 101 13 [3,1,12,9,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step342567 : Forces 13 101 13 [3,1,0,9,10,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342568 : Forces 13 101 13 [3,1,0,9,10,11,7,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246385 : Forces 13 101 12 [3,1,0,9,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342567⟩, True.intro⟩, step342568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342569 : Forces 13 101 13 [3,1,0,9,10,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342570 : Forces 13 101 13 [3,1,12,9,10,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342571 : Forces 13 101 13 [3,1,0,9,10,12,7,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step342572 : Forces 13 101 13 [3,1,0,9,10,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step246386 : Forces 13 101 12 [3,1,0,9,10,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342570⟩, True.intro⟩, True.intro⟩, step342571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342572⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246387 : Forces 13 101 12 [3,1,0,9,10,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161307 : Forces 13 101 11 [3,1,0,9,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246384⟩, True.intro⟩, True.intro⟩, step246385⟩, True.intro⟩, step246386⟩, True.intro⟩, step246387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246388 : Forces 13 101 12 [3,1,0,9,0,10,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400546 : Forces 13 101 14 [3,1,11,9,0,10,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step430799 : Forces 13 101 15 [3,1,11,9,13,10,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430800 : Forces 13 101 15 [3,1,11,9,13,10,7,14,5,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step430801 : Forces 13 101 15 [3,1,11,9,13,10,7,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step400547 : Forces 13 101 14 [3,1,11,9,13,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430800⟩, True.intro⟩, step430801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400548 : Forces 13 101 14 [3,1,11,9,0,10,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step400549 : Forces 13 101 14 [3,1,11,9,0,10,7,0,5,13,6,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step342573 : Forces 13 101 13 [3,1,11,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400547⟩, True.intro⟩, True.intro⟩, step400548⟩, True.intro⟩, step400549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246389 : Forces 13 101 12 [3,1,11,9,0,10,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342573
  decide +kernel

theorem step342574 : Forces 13 101 13 [3,1,0,9,11,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342575 : Forces 13 101 13 [3,1,12,9,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step342576 : Forces 13 101 13 [3,1,0,9,11,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342577 : Forces 13 101 13 [3,1,0,9,11,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246390 : Forces 13 101 12 [3,1,0,9,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342576⟩, True.intro⟩, step342577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342578 : Forces 13 101 13 [3,1,0,9,0,10,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342579 : Forces 13 101 13 [3,1,12,9,0,10,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400550 : Forces 13 101 14 [3,1,0,9,12,10,7,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400551 : Forces 13 101 14 [3,1,13,9,12,10,7,11,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400552 : Forces 13 101 14 [3,1,0,9,12,10,7,11,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342580 : Forces 13 101 13 [3,1,0,9,12,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step400550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342581 : Forces 13 101 13 [3,1,0,9,0,10,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step246391 : Forces 13 101 12 [3,1,0,9,0,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342579⟩, True.intro⟩, step342580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246392 : Forces 13 101 12 [3,1,0,9,0,10,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step161308 : Forces 13 101 11 [3,1,0,9,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246389⟩, True.intro⟩, step246390⟩, True.intro⟩, True.intro⟩, step246391⟩, True.intro⟩, step246392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246393 : Forces 13 101 12 [3,1,0,9,0,0,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246394 : Forces 13 101 12 [3,1,11,9,0,0,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342582 : Forces 13 101 13 [3,1,0,9,11,0,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342583 : Forces 13 101 13 [3,1,12,9,11,0,7,10,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step400553 : Forces 13 101 14 [3,1,0,9,11,12,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400554 : Forces 13 101 14 [3,1,13,9,11,12,7,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400555 : Forces 13 101 14 [3,1,0,9,11,12,7,10,5,13,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step342584 : Forces 13 101 13 [3,1,0,9,11,12,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400554⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342585 : Forces 13 101 13 [3,1,0,9,11,0,7,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246395 : Forces 13 101 12 [3,1,0,9,11,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342583⟩, True.intro⟩, True.intro⟩, step342584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342586 : Forces 13 101 13 [3,1,0,9,0,11,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342587 : Forces 13 101 13 [3,1,12,9,0,11,7,10,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step400556 : Forces 13 101 14 [3,1,0,9,12,11,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400557 : Forces 13 101 14 [3,1,13,9,12,11,7,10,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400558 : Forces 13 101 14 [3,1,0,9,12,11,7,10,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342588 : Forces 13 101 13 [3,1,0,9,12,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342589 : Forces 13 101 13 [3,1,0,9,0,11,7,10,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246396 : Forces 13 101 12 [3,1,0,9,0,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342587⟩, True.intro⟩, step342588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246397 : Forces 13 101 12 [3,1,0,9,0,0,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161309 : Forces 13 101 11 [3,1,0,9,0,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246394⟩, True.intro⟩, step246395⟩, step246396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161310 : Forces 13 101 11 [3,1,0,9,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step96379 : Forces 13 101 10 [3,1,0,9,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161306⟩, True.intro⟩, step161307⟩, step161308⟩, True.intro⟩, step161309⟩, True.intro⟩, step161310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161311 : Forces 13 101 11 [3,1,0,0,9,0,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step342590 : Forces 13 101 13 [3,1,10,0,9,0,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step342591 : Forces 13 101 13 [3,1,10,12,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step400559 : Forces 13 101 14 [3,1,10,0,9,12,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443868 : Forces 13 101 16 [3,1,10,13,9,12,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443869 : Forces 13 101 16 [3,1,10,13,9,12,7,15,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step443870 : Forces 13 101 16 [3,1,10,13,9,12,7,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430802 : Forces 13 101 15 [3,1,10,13,9,12,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step443868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443869⟩, True.intro⟩, step443870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400560 : Forces 13 101 14 [3,1,10,13,9,12,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430802
  decide +kernel

theorem step443871 : Forces 13 101 16 [3,1,10,0,9,12,7,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443872 : Forces 13 101 16 [3,1,10,15,9,12,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443873 : Forces 13 101 16 [3,1,10,0,9,12,7,13,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step430803 : Forces 13 101 15 [3,1,10,0,9,12,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400561 : Forces 13 101 14 [3,1,10,0,9,12,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430803
  decide +kernel

theorem step400562 : Forces 13 101 14 [3,1,10,0,9,12,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342592 : Forces 13 101 13 [3,1,10,0,9,12,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400561⟩, True.intro⟩, step400562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400563 : Forces 13 101 14 [3,1,10,0,9,0,7,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step400564 : Forces 13 101 14 [3,1,10,13,9,0,7,12,5,0,6,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step443874 : Forces 13 101 16 [3,1,10,0,9,13,7,12,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443875 : Forces 13 101 16 [3,1,10,15,9,13,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step443876 : Forces 13 101 16 [3,1,10,0,9,13,7,12,5,15,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step430804 : Forces 13 101 15 [3,1,10,0,9,13,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step443874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400565 : Forces 13 101 14 [3,1,10,0,9,13,7,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430804
  decide +kernel

theorem step400566 : Forces 13 101 14 [3,1,10,0,9,0,7,12,5,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step342593 : Forces 13 101 13 [3,1,10,0,9,0,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step400563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400564⟩, True.intro⟩, step400565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342594 : Forces 13 101 13 [3,1,10,0,9,0,7,0,5,12,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step246398 : Forces 13 101 12 [3,1,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342591⟩, True.intro⟩, step342592⟩, True.intro⟩, step342593⟩, True.intro⟩, step342594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161312 : Forces 13 101 11 [3,1,10,0,9,0,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246398
  decide +kernel

theorem step246399 : Forces 13 101 12 [3,1,0,10,9,0,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step246400 : Forces 13 101 12 [3,1,11,10,9,0,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step342595 : Forces 13 101 13 [3,1,0,10,9,11,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342596 : Forces 13 101 13 [3,1,12,10,9,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step342597 : Forces 13 101 13 [3,1,0,10,9,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step342598 : Forces 13 101 13 [3,1,0,10,9,11,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246401 : Forces 13 101 12 [3,1,0,10,9,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342597⟩, True.intro⟩, step342598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342599 : Forces 13 101 13 [3,1,0,10,9,0,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step342600 : Forces 13 101 13 [3,1,12,10,9,0,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step342601 : Forces 13 101 13 [3,1,0,10,9,12,7,11,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step342602 : Forces 13 101 13 [3,1,0,10,9,0,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step246402 : Forces 13 101 12 [3,1,0,10,9,0,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342600⟩, True.intro⟩, True.intro⟩, step342601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246403 : Forces 13 101 12 [3,1,0,10,9,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step161313 : Forces 13 101 11 [3,1,0,10,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246400⟩, True.intro⟩, True.intro⟩, step246401⟩, True.intro⟩, step246402⟩, True.intro⟩, step246403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246404 : Forces 13 101 12 [3,1,0,0,9,10,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400567 : Forces 13 101 14 [3,1,11,0,9,10,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430805 : Forces 13 101 15 [3,1,11,13,9,10,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430806 : Forces 13 101 15 [3,1,11,13,9,10,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step430807 : Forces 13 101 15 [3,1,11,13,9,10,7,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step400568 : Forces 13 101 14 [3,1,11,13,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430806⟩, True.intro⟩, step430807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430808 : Forces 13 101 15 [3,1,11,0,9,10,7,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430809 : Forces 13 101 15 [3,1,11,14,9,10,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step430810 : Forces 13 101 15 [3,1,11,0,9,10,7,13,5,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step400569 : Forces 13 101 14 [3,1,11,0,9,10,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400570 : Forces 13 101 14 [3,1,11,0,9,10,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342603 : Forces 13 101 13 [3,1,11,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400569⟩, True.intro⟩, step400570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246405 : Forces 13 101 12 [3,1,11,0,9,10,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342603
  decide +kernel

theorem step342604 : Forces 13 101 13 [3,1,0,11,9,10,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step430811 : Forces 13 101 15 [3,1,12,11,9,10,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430812 : Forces 13 101 15 [3,1,12,11,9,10,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step430813 : Forces 13 101 15 [3,1,12,11,9,10,7,0,5,14,6,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step400571 : Forces 13 101 14 [3,1,12,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430812⟩, True.intro⟩, step430813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342605 : Forces 13 101 13 [3,1,12,11,9,10,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400571
  decide +kernel

theorem step342606 : Forces 13 101 13 [3,1,0,11,9,10,7,12,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step342607 : Forces 13 101 13 [3,1,0,11,9,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246406 : Forces 13 101 12 [3,1,0,11,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342605⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342606⟩, True.intro⟩, step342607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342608 : Forces 13 101 13 [3,1,0,0,9,10,7,11,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342609 : Forces 13 101 13 [3,1,12,0,9,10,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step400572 : Forces 13 101 14 [3,1,0,12,9,10,7,11,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400573 : Forces 13 101 14 [3,1,13,12,9,10,7,11,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step400574 : Forces 13 101 14 [3,1,0,12,9,10,7,11,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342610 : Forces 13 101 13 [3,1,0,12,9,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step400572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342611 : Forces 13 101 13 [3,1,0,0,9,10,7,11,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step246407 : Forces 13 101 12 [3,1,0,0,9,10,7,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step342608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342609⟩, step342610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246408 : Forces 13 101 12 [3,1,0,0,9,10,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161314 : Forces 13 101 11 [3,1,0,0,9,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246405⟩, step246406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246407⟩, True.intro⟩, step246408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246409 : Forces 13 101 12 [3,1,0,0,9,0,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246410 : Forces 13 101 12 [3,1,11,0,9,0,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342612 : Forces 13 101 13 [3,1,0,11,9,0,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step430814 : Forces 13 101 15 [3,1,12,11,9,0,7,10,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step430815 : Forces 13 101 15 [3,1,12,11,9,14,7,10,5,0,6,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step430816 : Forces 13 101 15 [3,1,12,11,9,0,7,10,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step400575 : Forces 13 101 14 [3,1,12,11,9,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step430814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342613 : Forces 13 101 13 [3,1,12,11,9,0,7,10,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400575
  decide +kernel

theorem step400576 : Forces 13 101 14 [3,1,0,11,9,12,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400577 : Forces 13 101 14 [3,1,13,11,9,12,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400578 : Forces 13 101 14 [3,1,0,11,9,12,7,10,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342614 : Forces 13 101 13 [3,1,0,11,9,12,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400577⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342615 : Forces 13 101 13 [3,1,0,11,9,0,7,10,5,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step246411 : Forces 13 101 12 [3,1,0,11,9,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342613⟩, True.intro⟩, True.intro⟩, step342614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342616 : Forces 13 101 13 [3,1,0,0,9,11,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step430817 : Forces 13 101 15 [3,1,12,0,9,11,7,10,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430818 : Forces 13 101 15 [3,1,12,14,9,11,7,10,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step430819 : Forces 13 101 15 [3,1,12,0,9,11,7,10,5,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step400579 : Forces 13 101 14 [3,1,12,0,9,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step430817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342617 : Forces 13 101 13 [3,1,12,0,9,11,7,10,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step400579
  decide +kernel

theorem step400580 : Forces 13 101 14 [3,1,0,12,9,11,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400581 : Forces 13 101 14 [3,1,13,12,9,11,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400582 : Forces 13 101 14 [3,1,0,12,9,11,7,10,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342618 : Forces 13 101 13 [3,1,0,12,9,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342619 : Forces 13 101 13 [3,1,0,0,9,11,7,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246412 : Forces 13 101 12 [3,1,0,0,9,11,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342617⟩, step342618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246413 : Forces 13 101 12 [3,1,0,0,9,0,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161315 : Forces 13 101 11 [3,1,0,0,9,0,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246410⟩, step246411⟩, True.intro⟩, step246412⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161316 : Forces 13 101 11 [3,1,0,0,9,0,7,0,5,10,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step96380 : Forces 13 101 10 [3,1,0,0,9,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161312⟩, step161313⟩, True.intro⟩, step161314⟩, True.intro⟩, step161315⟩, True.intro⟩, step161316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161317 : Forces 13 101 11 [3,1,0,0,0,9,7,0,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step342620 : Forces 13 101 13 [3,1,10,0,0,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step400583 : Forces 13 101 14 [3,1,10,12,0,9,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step400584 : Forces 13 101 14 [3,1,10,12,13,9,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step400585 : Forces 13 101 14 [3,1,10,12,0,9,7,13,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step400586 : Forces 13 101 14 [3,1,10,12,0,9,7,0,5,13,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step342621 : Forces 13 101 13 [3,1,10,12,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400584⟩, True.intro⟩, True.intro⟩, step400585⟩, True.intro⟩, step400586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400587 : Forces 13 101 14 [3,1,10,0,12,9,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step443877 : Forces 13 101 16 [3,1,10,13,12,9,7,0,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443878 : Forces 13 101 16 [3,1,10,13,12,9,7,15,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step443879 : Forces 13 101 16 [3,1,10,13,12,9,7,0,5,15,6,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step430820 : Forces 13 101 15 [3,1,10,13,12,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step443877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443878⟩, True.intro⟩, step443879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400588 : Forces 13 101 14 [3,1,10,13,12,9,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430820
  decide +kernel

theorem step443880 : Forces 13 101 16 [3,1,10,0,12,9,7,13,5,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443881 : Forces 13 101 16 [3,1,10,15,12,9,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step443882 : Forces 13 101 16 [3,1,10,0,12,9,7,13,5,15,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step430821 : Forces 13 101 15 [3,1,10,0,12,9,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step443880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400589 : Forces 13 101 14 [3,1,10,0,12,9,7,13,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step430821
  decide +kernel

theorem step400590 : Forces 13 101 14 [3,1,10,0,12,9,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342622 : Forces 13 101 13 [3,1,10,0,12,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400589⟩, True.intro⟩, step400590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342623 : Forces 13 101 13 [3,1,10,0,0,9,7,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step342624 : Forces 13 101 13 [3,1,10,0,0,9,7,0,5,12,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x1325071e58841842082102),(1666,p 0x25081a2108)] ?_
  decide +kernel

theorem step246414 : Forces 13 101 12 [3,1,10,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step342621⟩, step342622⟩, True.intro⟩, True.intro⟩, step342623⟩, True.intro⟩, step342624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161318 : Forces 13 101 11 [3,1,10,0,0,9,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step246414
  decide +kernel

theorem step246415 : Forces 13 101 12 [3,1,0,10,0,9,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step400591 : Forces 13 101 14 [3,1,11,10,0,9,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step400592 : Forces 13 101 14 [3,1,11,10,13,9,7,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 6 22 ?_
  decide +kernel

theorem step400593 : Forces 13 101 14 [3,1,11,10,0,9,7,13,5,0,6,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step400594 : Forces 13 101 14 [3,1,11,10,0,9,7,0,5,13,6,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step342625 : Forces 13 101 13 [3,1,11,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400592⟩, True.intro⟩, True.intro⟩, step400593⟩, True.intro⟩, step400594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246416 : Forces 13 101 12 [3,1,11,10,0,9,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342625
  decide +kernel

theorem step342626 : Forces 13 101 13 [3,1,0,10,11,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342627 : Forces 13 101 13 [3,1,12,10,11,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400595 : Forces 13 101 14 [3,1,0,10,11,9,7,12,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400596 : Forces 13 101 14 [3,1,13,10,11,9,7,12,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step400597 : Forces 13 101 14 [3,1,0,10,11,9,7,12,5,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step342628 : Forces 13 101 13 [3,1,0,10,11,9,7,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step400595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342629 : Forces 13 101 13 [3,1,0,10,11,9,7,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246417 : Forces 13 101 12 [3,1,0,10,11,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342628⟩, True.intro⟩, step342629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246418 : Forces 13 101 12 [3,1,0,10,0,9,7,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246419 : Forces 13 101 12 [3,1,0,10,0,9,7,0,5,11,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step161319 : Forces 13 101 11 [3,1,0,10,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246416⟩, True.intro⟩, step246417⟩, True.intro⟩, True.intro⟩, step246418⟩, True.intro⟩, step246419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246420 : Forces 13 101 12 [3,1,0,0,10,9,7,0,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step400598 : Forces 13 101 14 [3,1,11,0,10,9,7,0,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step430822 : Forces 13 101 15 [3,1,11,13,10,9,7,0,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step430823 : Forces 13 101 15 [3,1,11,13,10,9,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step430824 : Forces 13 101 15 [3,1,11,13,10,9,7,0,5,14,6,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step400599 : Forces 13 101 14 [3,1,11,13,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step430822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430823⟩, True.intro⟩, step430824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430825 : Forces 13 101 15 [3,1,11,0,10,9,7,13,5,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step430826 : Forces 13 101 15 [3,1,11,14,10,9,7,13,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step430827 : Forces 13 101 15 [3,1,11,0,10,9,7,13,5,14,6,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step400600 : Forces 13 101 14 [3,1,11,0,10,9,7,13,5,0,6,2] [] Required := by
  refine splitGap ?_ step430825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400601 : Forces 13 101 14 [3,1,11,0,10,9,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step342630 : Forces 13 101 13 [3,1,11,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step400598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step400599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400600⟩, True.intro⟩, step400601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246421 : Forces 13 101 12 [3,1,11,0,10,9,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step342630
  decide +kernel

theorem step342631 : Forces 13 101 13 [3,1,0,11,10,9,7,0,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step342632 : Forces 13 101 13 [3,1,12,11,10,9,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step342633 : Forces 13 101 13 [3,1,0,11,10,9,7,12,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step400602 : Forces 13 101 14 [3,1,0,11,10,9,7,0,5,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step400603 : Forces 13 101 14 [3,1,13,11,10,9,7,0,5,12,6,2] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step400604 : Forces 13 101 14 [3,1,0,11,10,9,7,13,5,12,6,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step342634 : Forces 13 101 13 [3,1,0,11,10,9,7,0,5,12,6,2] [] Required := by
  refine splitGap ?_ step400602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246422 : Forces 13 101 12 [3,1,0,11,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step342631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342633⟩, True.intro⟩, step342634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246423 : Forces 13 101 12 [3,1,0,0,10,9,7,11,5,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step246424 : Forces 13 101 12 [3,1,0,0,10,9,7,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step161320 : Forces 13 101 11 [3,1,0,0,10,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step246420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246421⟩, step246422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246423⟩, True.intro⟩, step246424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246425 : Forces 13 101 12 [3,1,0,0,0,9,7,10,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246426 : Forces 13 101 12 [3,1,11,0,0,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step342635 : Forces 13 101 13 [3,1,0,11,0,9,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342636 : Forces 13 101 13 [3,1,12,11,0,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400605 : Forces 13 101 14 [3,1,0,11,12,9,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400606 : Forces 13 101 14 [3,1,13,11,12,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400607 : Forces 13 101 14 [3,1,0,11,12,9,7,10,5,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step342637 : Forces 13 101 13 [3,1,0,11,12,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342638 : Forces 13 101 13 [3,1,0,11,0,9,7,10,5,12,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step246427 : Forces 13 101 12 [3,1,0,11,0,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342636⟩, True.intro⟩, step342637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342639 : Forces 13 101 13 [3,1,0,0,11,9,7,10,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step342640 : Forces 13 101 13 [3,1,12,0,11,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step400608 : Forces 13 101 14 [3,1,0,12,11,9,7,10,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400609 : Forces 13 101 14 [3,1,13,12,11,9,7,10,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step400610 : Forces 13 101 14 [3,1,0,12,11,9,7,10,5,13,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step342641 : Forces 13 101 13 [3,1,0,12,11,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step400608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342642 : Forces 13 101 13 [3,1,0,0,11,9,7,10,5,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step246428 : Forces 13 101 12 [3,1,0,0,11,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step342639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342640⟩, step342641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246429 : Forces 13 101 12 [3,1,0,0,0,9,7,10,5,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step161321 : Forces 13 101 11 [3,1,0,0,0,9,7,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step246425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246426⟩, step246427⟩, step246428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161322 : Forces 13 101 11 [3,1,0,0,0,9,7,0,5,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step96381 : Forces 13 101 10 [3,1,0,0,0,9,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step161317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161318⟩, step161319⟩, step161320⟩, True.intro⟩, True.intro⟩, step161321⟩, True.intro⟩, step161322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161323 : Forces 13 101 11 [3,1,0,0,0,0,7,9,5,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step161324 : Forces 13 101 11 [3,1,10,0,0,0,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step246430 : Forces 13 101 12 [3,1,0,10,0,0,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step246431 : Forces 13 101 12 [3,1,11,10,0,0,7,9,5,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step246432 : Forces 13 101 12 [3,1,0,10,11,0,7,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step342643 : Forces 13 101 13 [3,1,0,10,0,11,7,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342644 : Forces 13 101 13 [3,1,12,10,0,11,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400611 : Forces 13 101 14 [3,1,0,10,12,11,7,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400612 : Forces 13 101 14 [3,1,13,10,12,11,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400613 : Forces 13 101 14 [3,1,0,10,12,11,7,9,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step342645 : Forces 13 101 13 [3,1,0,10,12,11,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342646 : Forces 13 101 13 [3,1,0,10,0,11,7,9,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step246433 : Forces 13 101 12 [3,1,0,10,0,11,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342644⟩, True.intro⟩, step342645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246434 : Forces 13 101 12 [3,1,0,10,0,0,7,9,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161325 : Forces 13 101 11 [3,1,0,10,0,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246431⟩, True.intro⟩, step246432⟩, step246433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246435 : Forces 13 101 12 [3,1,0,0,10,0,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step246436 : Forces 13 101 12 [3,1,11,0,10,0,7,9,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step246437 : Forces 13 101 12 [3,1,0,11,10,0,7,9,5,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step246438 : Forces 13 101 12 [3,1,0,0,10,11,7,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step246439 : Forces 13 101 12 [3,1,0,0,10,0,7,9,5,11,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step161326 : Forces 13 101 11 [3,1,0,0,10,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246436⟩, step246437⟩, True.intro⟩, step246438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246440 : Forces 13 101 12 [3,1,0,0,0,10,7,9,5,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step246441 : Forces 13 101 12 [3,1,11,0,0,10,7,9,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x32629229481e58841842082102),(1,p 0x294a1a2108),(2,p 0x162108)] ?_
  decide +kernel

theorem step342647 : Forces 13 101 13 [3,1,0,11,0,10,7,9,5,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step342648 : Forces 13 101 13 [3,1,12,11,0,10,7,9,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step400614 : Forces 13 101 14 [3,1,0,11,12,10,7,9,5,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step400615 : Forces 13 101 14 [3,1,13,11,12,10,7,9,5,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400616 : Forces 13 101 14 [3,1,0,11,12,10,7,9,5,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step342649 : Forces 13 101 13 [3,1,0,11,12,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step400614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step342650 : Forces 13 101 13 [3,1,0,11,0,10,7,9,5,12,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step246442 : Forces 13 101 12 [3,1,0,11,0,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step342647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step342648⟩, True.intro⟩, step342649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step342650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step246443 : Forces 13 101 12 [3,1,0,0,11,10,7,9,5,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step246444 : Forces 13 101 12 [3,1,0,0,0,10,7,9,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step161327 : Forces 13 101 11 [3,1,0,0,0,10,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step246440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step246441⟩, step246442⟩, step246443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step246444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161328 : Forces 13 101 11 [3,1,0,0,0,0,7,9,5,10,6,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step96382 : Forces 13 101 10 [3,1,0,0,0,0,7,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step161323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161324⟩, step161325⟩, step161326⟩, step161327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96383 : Forces 13 101 10 [3,1,0,0,0,0,7,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47005 : Forces 13 101 9 [3,1,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step96377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96378⟩, step96379⟩, step96380⟩, step96381⟩, True.intro⟩, step96382⟩, True.intro⟩, step96383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20504 : Forces 13 101 8 [3,1,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47005
  decide +kernel

end Pure13L101

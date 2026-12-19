import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33307 : Forces 13 101 9 [1,3,0,7,0,0,0,0,5,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca69a239482c518828c2),(1,p 0xc98b50c5a49a689e314824418820c2),(1,p 0x64c5a89a279a29481c318818c2)] ?_
  decide +kernel

theorem step33308 : Forces 13 101 9 [1,3,8,7,0,0,0,0,5,6,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step71541 : Forces 13 101 10 [1,3,0,7,8,0,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71542 : Forces 13 101 10 [1,3,9,7,8,0,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step129693 : Forces 13 101 11 [1,3,0,7,8,9,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129694 : Forces 13 101 11 [1,3,10,7,8,9,0,0,5,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step295570 : Forces 13 101 13 [1,3,0,7,8,9,10,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295571 : Forces 13 101 13 [1,3,12,7,8,9,10,0,5,6,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step295572 : Forces 13 101 13 [1,3,0,7,8,9,10,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step373121 : Forces 13 101 14 [1,3,0,7,8,9,10,0,5,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373122 : Forces 13 101 14 [1,3,13,7,8,9,10,0,5,6,12,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step373123 : Forces 13 101 14 [1,3,0,7,8,9,10,13,5,6,12,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step295573 : Forces 13 101 13 [1,3,0,7,8,9,10,0,5,6,12,2] [] Required := by
  refine splitGap ?_ step373121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204591 : Forces 13 101 12 [1,3,0,7,8,9,10,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295572⟩, True.intro⟩, True.intro⟩, step295573⟩, True.intro⟩
  decide +kernel

theorem step129695 : Forces 13 101 11 [1,3,0,7,8,9,10,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204591
  decide +kernel

theorem step129696 : Forces 13 101 11 [1,3,0,7,8,9,0,10,5,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129697 : Forces 13 101 11 [1,3,0,7,8,9,0,0,5,6,10,2] [] Required := by
  refine priced 4 [(1,p 0xaa239cc24318818c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step71543 : Forces 13 101 10 [1,3,0,7,8,9,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129695⟩, step129696⟩, True.intro⟩, True.intro⟩, step129697⟩, True.intro⟩
  decide +kernel

theorem step129698 : Forces 13 101 11 [1,3,0,7,8,0,9,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129699 : Forces 13 101 11 [1,3,10,7,8,0,9,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step295574 : Forces 13 101 13 [1,3,0,7,8,10,9,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295575 : Forces 13 101 13 [1,3,12,7,8,10,9,0,5,6,0,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step295576 : Forces 13 101 13 [1,3,0,7,8,10,9,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step295577 : Forces 13 101 13 [1,3,0,7,8,10,9,0,5,6,12,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step204592 : Forces 13 101 12 [1,3,0,7,8,10,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295575⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295576⟩, True.intro⟩, True.intro⟩, step295577⟩, True.intro⟩
  decide +kernel

theorem step129700 : Forces 13 101 11 [1,3,0,7,8,10,9,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204592
  decide +kernel

theorem step129701 : Forces 13 101 11 [1,3,0,7,8,0,9,10,5,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129702 : Forces 13 101 11 [1,3,0,7,8,0,9,0,5,6,10,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step71544 : Forces 13 101 10 [1,3,0,7,8,0,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129699⟩, True.intro⟩, True.intro⟩, step129700⟩, True.intro⟩, step129701⟩, True.intro⟩, True.intro⟩, step129702⟩, True.intro⟩
  decide +kernel

theorem step71545 : Forces 13 101 10 [1,3,0,7,8,0,0,9,5,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71546 : Forces 13 101 10 [1,3,0,7,8,0,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33309 : Forces 13 101 9 [1,3,0,7,8,0,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71542⟩, True.intro⟩, True.intro⟩, step71543⟩, step71544⟩, step71545⟩, True.intro⟩, True.intro⟩, step71546⟩, True.intro⟩
  decide +kernel

theorem step71547 : Forces 13 101 10 [1,3,0,7,0,8,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step71548 : Forces 13 101 10 [1,3,9,7,0,8,0,0,5,6,0,2] [] Required := by
  refine priced 10003 [(179,p 0x3262d4316932a9473111ca40c51862883142),(178,p 0x3262d431692aa94730f1ca40c51852882942),(179,p 0xc98b50c5a4aaa49cc3c62902946),(1607,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step129703 : Forces 13 101 11 [1,3,0,7,9,8,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129704 : Forces 13 101 11 [1,3,10,7,9,8,0,0,5,6,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step295578 : Forces 13 101 13 [1,3,0,7,9,8,10,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295579 : Forces 13 101 13 [1,3,12,7,9,8,10,0,5,6,0,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step295580 : Forces 13 101 13 [1,3,0,7,9,8,10,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295581 : Forces 13 101 13 [1,3,0,7,9,8,10,0,5,6,12,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204593 : Forces 13 101 12 [1,3,0,7,9,8,10,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295580⟩, True.intro⟩, True.intro⟩, step295581⟩, True.intro⟩
  decide +kernel

theorem step129705 : Forces 13 101 11 [1,3,0,7,9,8,10,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204593
  decide +kernel

theorem step129706 : Forces 13 101 11 [1,3,0,7,9,8,0,10,5,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a18b48c5a0a94730939439c834618830c2),(833,p 0xc98b50c5a462d04c839839ca24418820c2)] ?_
  decide +kernel

theorem step129707 : Forces 13 101 11 [1,3,0,7,9,8,0,0,5,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step71549 : Forces 13 101 10 [1,3,0,7,9,8,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129705⟩, step129706⟩, True.intro⟩, True.intro⟩, step129707⟩, True.intro⟩
  decide +kernel

theorem step71550 : Forces 13 101 10 [1,3,0,7,0,8,9,0,5,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step71551 : Forces 13 101 10 [1,3,0,7,0,8,0,9,5,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step71552 : Forces 13 101 10 [1,3,0,7,0,8,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33310 : Forces 13 101 9 [1,3,0,7,0,8,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71548⟩, True.intro⟩, step71549⟩, True.intro⟩, step71550⟩, step71551⟩, True.intro⟩, True.intro⟩, step71552⟩, True.intro⟩
  decide +kernel

theorem step33311 : Forces 13 101 9 [1,3,0,7,0,0,8,0,5,6,0,2] [] Required := by
  refine priced 10002 [(294,p 0x64c5a862d264a41c99e39482c518828c2),(294,p 0x64c5a862d254a41c89e39482c418820c2),(294,p 0x64c5a862d254a41c89e394824418820c2),(589,p 0x64c5a862d254941c79e314824418820c2),(588,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step33312 : Forces 13 101 9 [1,3,0,7,0,0,0,8,5,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a862d231682a9a239482c518828c2),(2,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x64c5a862d231682699e31482c418820c2),(1,p 0x64c5a862d231682689a314824418820c2)] ?_
  decide +kernel

theorem step33313 : Forces 13 101 9 [1,3,0,7,0,0,0,0,5,6,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xaa679e314824418820c2),(1666,p 0x2279a294a)] ?_
  decide +kernel

theorem step14685 : Forces 13 101 8 [1,3,0,7,0,0,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step33307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33308⟩, True.intro⟩, step33309⟩, step33310⟩, step33311⟩, step33312⟩, True.intro⟩, True.intro⟩, step33313⟩, True.intro⟩
  decide +kernel

theorem step33314 : Forces 13 101 9 [1,3,0,0,7,0,0,0,5,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca6990628f2c518828c2),(1,p 0xc98b50c5a49a688e628d24418820c2),(1,p 0x64c5a89a278c628b1c318818c2)] ?_
  decide +kernel

theorem step33315 : Forces 13 101 9 [1,3,8,0,7,0,0,0,5,6,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step71553 : Forces 13 101 10 [1,3,0,8,7,0,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c831439882c518828c2),(1,p 0x64c5a862d24d3447314318824418820c2),(1,p 0x19316a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step71554 : Forces 13 101 10 [1,3,9,8,7,0,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d26534c83143988),(1,p 0x64c5a862d24d34473143188),(1,p 0x19316a2689e318a)] ?_
  decide +kernel

theorem step129708 : Forces 13 101 11 [1,3,0,8,7,9,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129709 : Forces 13 101 11 [1,3,10,8,7,9,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step295582 : Forces 13 101 13 [1,3,0,8,7,9,10,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295583 : Forces 13 101 13 [1,3,12,8,7,9,10,0,5,6,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step295584 : Forces 13 101 13 [1,3,0,8,7,9,10,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step373124 : Forces 13 101 14 [1,3,0,8,7,9,10,0,5,6,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step373125 : Forces 13 101 14 [1,3,13,8,7,9,10,0,5,6,12,2] [] Required := by
  refine collision 0 4 8 12 25 ?_
  decide +kernel

theorem step373126 : Forces 13 101 14 [1,3,0,8,7,9,10,13,5,6,12,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step295585 : Forces 13 101 13 [1,3,0,8,7,9,10,0,5,6,12,2] [] Required := by
  refine splitGap ?_ step373124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373126⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step204594 : Forces 13 101 12 [1,3,0,8,7,9,10,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295584⟩, True.intro⟩, True.intro⟩, step295585⟩, True.intro⟩
  decide +kernel

theorem step129710 : Forces 13 101 11 [1,3,0,8,7,9,10,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204594
  decide +kernel

theorem step129711 : Forces 13 101 11 [1,3,0,8,7,9,0,10,5,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129712 : Forces 13 101 11 [1,3,0,8,7,9,0,0,5,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71555 : Forces 13 101 10 [1,3,0,8,7,9,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129709⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129710⟩, step129711⟩, True.intro⟩, True.intro⟩, step129712⟩, True.intro⟩
  decide +kernel

theorem step129713 : Forces 13 101 11 [1,3,0,8,7,0,9,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129714 : Forces 13 101 11 [1,3,10,8,7,0,9,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step295586 : Forces 13 101 13 [1,3,0,8,7,10,9,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295587 : Forces 13 101 13 [1,3,12,8,7,10,9,0,5,6,0,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step295588 : Forces 13 101 13 [1,3,0,8,7,10,9,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295589 : Forces 13 101 13 [1,3,0,8,7,10,9,0,5,6,12,2] [] Required := by
  refine collision 3 6 8 12 25 ?_
  decide +kernel

theorem step204595 : Forces 13 101 12 [1,3,0,8,7,10,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295588⟩, True.intro⟩, True.intro⟩, step295589⟩, True.intro⟩
  decide +kernel

theorem step129715 : Forces 13 101 11 [1,3,0,8,7,10,9,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204595
  decide +kernel

theorem step129716 : Forces 13 101 11 [1,3,0,8,7,0,9,10,5,6,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step129717 : Forces 13 101 11 [1,3,0,8,7,0,9,0,5,6,10,2] [] Required := by
  refine priced 9 [(1,p 0x32520e44731439882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step71556 : Forces 13 101 10 [1,3,0,8,7,0,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129714⟩, True.intro⟩, True.intro⟩, step129715⟩, True.intro⟩, step129716⟩, True.intro⟩, True.intro⟩, step129717⟩, True.intro⟩
  decide +kernel

theorem step71557 : Forces 13 101 10 [1,3,0,8,7,0,0,9,5,6,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d4316918b4154c831439882c518828c2),(370,p 0x3262d4316918b41544731431882c518828c2),(1111,p 0xb5ac318c)] ?_
  decide +kernel

theorem step71558 : Forces 13 101 10 [1,3,0,8,7,0,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33316 : Forces 13 101 9 [1,3,0,8,7,0,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71554⟩, True.intro⟩, True.intro⟩, step71555⟩, step71556⟩, step71557⟩, True.intro⟩, True.intro⟩, step71558⟩, True.intro⟩
  decide +kernel

theorem step71559 : Forces 13 101 10 [1,3,0,0,7,8,0,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step129718 : Forces 13 101 11 [1,3,9,0,7,8,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839478a41852082902),(1,p 0x3262d4316926990730739468841842082102),(1,p 0xc98b5134473982908)] ?_
  decide +kernel

theorem step129719 : Forces 13 101 11 [1,3,9,10,7,8,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step416158 : Forces 13 101 15 [1,3,9,0,7,8,10,0,5,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416159 : Forces 13 101 15 [1,3,9,14,7,8,10,0,5,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step416160 : Forces 13 101 15 [1,3,9,0,7,8,10,14,5,6,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416161 : Forces 13 101 15 [1,3,9,0,7,8,10,0,5,6,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step373127 : Forces 13 101 14 [1,3,9,0,7,8,10,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step416158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416160⟩, True.intro⟩, True.intro⟩, step416161⟩, True.intro⟩
  decide +kernel

theorem step295590 : Forces 13 101 13 [1,3,9,0,7,8,10,0,5,6,0,2] [] Required := by
  refine advance 0 3 ?_ step373127
  decide +kernel

theorem step204596 : Forces 13 101 12 [1,3,9,0,7,8,10,0,5,6,0,2] [] Required := by
  refine advance 1 3 ?_ step295590
  decide +kernel

theorem step129720 : Forces 13 101 11 [1,3,9,0,7,8,10,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204596
  decide +kernel

theorem step129721 : Forces 13 101 11 [1,3,9,0,7,8,0,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129722 : Forces 13 101 11 [1,3,9,0,7,8,0,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71560 : Forces 13 101 10 [1,3,9,0,7,8,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129719⟩, True.intro⟩, True.intro⟩, step129720⟩, step129721⟩, True.intro⟩, True.intro⟩, step129722⟩, True.intro⟩
  decide +kernel

theorem step129723 : Forces 13 101 11 [1,3,0,9,7,8,0,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step129724 : Forces 13 101 11 [1,3,10,9,7,8,0,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c8),(1,p 0x19316a18b4934c839839ca),(1,p 0x64c5a89a239cc)] ?_
  decide +kernel

theorem step295591 : Forces 13 101 13 [1,3,0,9,7,8,10,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295592 : Forces 13 101 13 [1,3,12,9,7,8,10,0,5,6,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step295593 : Forces 13 101 13 [1,3,0,9,7,8,10,12,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step295594 : Forces 13 101 13 [1,3,0,9,7,8,10,0,5,6,12,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204597 : Forces 13 101 12 [1,3,0,9,7,8,10,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295593⟩, True.intro⟩, True.intro⟩, step295594⟩, True.intro⟩
  decide +kernel

theorem step129725 : Forces 13 101 11 [1,3,0,9,7,8,10,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204597
  decide +kernel

theorem step129726 : Forces 13 101 11 [1,3,0,9,7,8,0,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129727 : Forces 13 101 11 [1,3,0,9,7,8,0,0,5,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step71561 : Forces 13 101 10 [1,3,0,9,7,8,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129725⟩, step129726⟩, True.intro⟩, True.intro⟩, step129727⟩, True.intro⟩
  decide +kernel

theorem step129728 : Forces 13 101 11 [1,3,0,0,7,8,9,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295595 : Forces 13 101 13 [1,3,10,0,7,8,9,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295596 : Forces 13 101 13 [1,3,10,12,7,8,9,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step295597 : Forces 13 101 13 [1,3,10,0,7,8,9,12,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295598 : Forces 13 101 13 [1,3,10,0,7,8,9,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204598 : Forces 13 101 12 [1,3,10,0,7,8,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295597⟩, True.intro⟩, True.intro⟩, step295598⟩, True.intro⟩
  decide +kernel

theorem step129729 : Forces 13 101 11 [1,3,10,0,7,8,9,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204598
  decide +kernel

theorem step129730 : Forces 13 101 11 [1,3,0,10,7,8,9,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129731 : Forces 13 101 11 [1,3,0,0,7,8,9,10,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step129732 : Forces 13 101 11 [1,3,0,0,7,8,9,0,5,6,10,2] [] Required := by
  refine priced 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step71562 : Forces 13 101 10 [1,3,0,0,7,8,9,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129729⟩, step129730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129731⟩, True.intro⟩, True.intro⟩, step129732⟩, True.intro⟩
  decide +kernel

theorem step71563 : Forces 13 101 10 [1,3,0,0,7,8,0,9,5,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b41524e610728d2c518828c2)] ?_
  decide +kernel

theorem step71564 : Forces 13 101 10 [1,3,0,0,7,8,0,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33317 : Forces 13 101 9 [1,3,0,0,7,8,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71560⟩, step71561⟩, True.intro⟩, True.intro⟩, step71562⟩, step71563⟩, True.intro⟩, True.intro⟩, step71564⟩, True.intro⟩
  decide +kernel

theorem step71565 : Forces 13 101 10 [1,3,0,0,7,0,8,0,5,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step129733 : Forces 13 101 11 [1,3,9,0,7,0,8,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step129734 : Forces 13 101 11 [1,3,9,10,7,0,8,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step416162 : Forces 13 101 15 [1,3,9,0,7,10,8,0,5,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step416163 : Forces 13 101 15 [1,3,9,14,7,10,8,0,5,6,0,2] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a)] ?_
  decide +kernel

theorem step416164 : Forces 13 101 15 [1,3,9,0,7,10,8,14,5,6,0,2] [] Required := by
  refine collision 4 7 7 10 25 ?_
  decide +kernel

theorem step416165 : Forces 13 101 15 [1,3,9,0,7,10,8,0,5,6,14,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step373128 : Forces 13 101 14 [1,3,9,0,7,10,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step416162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416163⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416164⟩, True.intro⟩, True.intro⟩, step416165⟩, True.intro⟩
  decide +kernel

theorem step295599 : Forces 13 101 13 [1,3,9,0,7,10,8,0,5,6,0,2] [] Required := by
  refine advance 0 3 ?_ step373128
  decide +kernel

theorem step204599 : Forces 13 101 12 [1,3,9,0,7,10,8,0,5,6,0,2] [] Required := by
  refine advance 1 3 ?_ step295599
  decide +kernel

theorem step129735 : Forces 13 101 11 [1,3,9,0,7,10,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204599
  decide +kernel

theorem step129736 : Forces 13 101 11 [1,3,9,0,7,0,8,10,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step129737 : Forces 13 101 11 [1,3,9,0,7,0,8,0,5,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step71566 : Forces 13 101 10 [1,3,9,0,7,0,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step129734⟩, True.intro⟩, step129735⟩, True.intro⟩, step129736⟩, True.intro⟩, True.intro⟩, step129737⟩, True.intro⟩
  decide +kernel

theorem step129738 : Forces 13 101 11 [1,3,0,9,7,0,8,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step129739 : Forces 13 101 11 [1,3,10,9,7,0,8,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step295600 : Forces 13 101 13 [1,3,0,9,7,10,8,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step295601 : Forces 13 101 13 [1,3,12,9,7,10,8,0,5,6,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step295602 : Forces 13 101 13 [1,3,0,9,7,10,8,12,5,6,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step295603 : Forces 13 101 13 [1,3,0,9,7,10,8,0,5,6,12,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step204600 : Forces 13 101 12 [1,3,0,9,7,10,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295602⟩, True.intro⟩, True.intro⟩, step295603⟩, True.intro⟩
  decide +kernel

theorem step129740 : Forces 13 101 11 [1,3,0,9,7,10,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204600
  decide +kernel

theorem step129741 : Forces 13 101 11 [1,3,0,9,7,0,8,10,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step129742 : Forces 13 101 11 [1,3,0,9,7,0,8,0,5,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step71567 : Forces 13 101 10 [1,3,0,9,7,0,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129739⟩, True.intro⟩, True.intro⟩, step129740⟩, True.intro⟩, step129741⟩, True.intro⟩, True.intro⟩, step129742⟩, True.intro⟩
  decide +kernel

theorem step129743 : Forces 13 101 11 [1,3,0,0,7,9,8,0,5,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step295604 : Forces 13 101 13 [1,3,10,0,7,9,8,0,5,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step295605 : Forces 13 101 13 [1,3,10,12,7,9,8,0,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step295606 : Forces 13 101 13 [1,3,10,0,7,9,8,12,5,6,0,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step295607 : Forces 13 101 13 [1,3,10,0,7,9,8,0,5,6,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step204601 : Forces 13 101 12 [1,3,10,0,7,9,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step295604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step295605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295606⟩, True.intro⟩, True.intro⟩, step295607⟩, True.intro⟩
  decide +kernel

theorem step129744 : Forces 13 101 11 [1,3,10,0,7,9,8,0,5,6,0,2] [] Required := by
  refine advance 8 10 ?_ step204601
  decide +kernel

theorem step129745 : Forces 13 101 11 [1,3,0,10,7,9,8,0,5,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step129746 : Forces 13 101 11 [1,3,0,0,7,9,8,10,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step129747 : Forces 13 101 11 [1,3,0,0,7,9,8,0,5,6,10,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step71568 : Forces 13 101 10 [1,3,0,0,7,9,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step129743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129744⟩, step129745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129746⟩, True.intro⟩, True.intro⟩, step129747⟩, True.intro⟩
  decide +kernel

theorem step71569 : Forces 13 101 10 [1,3,0,0,7,0,8,9,5,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step71570 : Forces 13 101 10 [1,3,0,0,7,0,8,0,5,6,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step33318 : Forces 13 101 9 [1,3,0,0,7,0,8,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step71565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71566⟩, step71567⟩, True.intro⟩, step71568⟩, True.intro⟩, step71569⟩, True.intro⟩, True.intro⟩, step71570⟩, True.intro⟩
  decide +kernel

theorem step33319 : Forces 13 101 9 [1,3,0,0,7,0,0,8,5,6,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step33320 : Forces 13 101 9 [1,3,0,0,7,0,0,0,5,6,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x9a278c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step14686 : Forces 13 101 8 [1,3,0,0,7,0,0,0,5,6,0,2] [] Required := by
  refine splitGap ?_ step33314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33315⟩, step33316⟩, True.intro⟩, step33317⟩, step33318⟩, step33319⟩, True.intro⟩, True.intro⟩, step33320⟩, True.intro⟩
  decide +kernel

end Pure13L101

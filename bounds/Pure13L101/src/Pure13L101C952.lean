import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33300 : Forces 13 101 9 [1,3,0,0,0,0,0,6,5,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step33301 : Forces 13 101 9 [1,3,8,0,0,0,0,6,5,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step129669 : Forces 13 101 11 [1,3,0,8,0,0,0,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step129670 : Forces 13 101 11 [1,3,10,8,0,0,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step295510 : Forces 13 101 13 [1,3,0,8,10,0,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step295511 : Forces 13 101 13 [1,3,12,8,10,0,0,6,5,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c73143188),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step373021 : Forces 13 101 14 [1,3,0,8,10,12,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416082 : Forces 13 101 15 [1,3,13,8,10,12,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416083 : Forces 13 101 15 [1,3,13,8,10,12,14,6,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step416084 : Forces 13 101 15 [1,3,13,8,10,12,0,6,5,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step373022 : Forces 13 101 14 [1,3,13,8,10,12,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416083⟩, True.intro⟩, True.intro⟩, step416084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416085 : Forces 13 101 15 [1,3,0,8,10,12,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416086 : Forces 13 101 15 [1,3,14,8,10,12,13,6,5,0,7,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step416087 : Forces 13 101 15 [1,3,0,8,10,12,13,6,5,14,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step373023 : Forces 13 101 14 [1,3,0,8,10,12,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373024 : Forces 13 101 14 [1,3,0,8,10,12,0,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step295512 : Forces 13 101 13 [1,3,0,8,10,12,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373022⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373023⟩, True.intro⟩, True.intro⟩, step373024⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295513 : Forces 13 101 13 [1,3,0,8,10,0,12,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295514 : Forces 13 101 13 [1,3,0,8,10,0,0,6,5,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step204579 : Forces 13 101 12 [1,3,0,8,10,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295511⟩, True.intro⟩, True.intro⟩, step295512⟩, step295513⟩, True.intro⟩, True.intro⟩, step295514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129671 : Forces 13 101 11 [1,3,0,8,10,0,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204579
  decide +kernel

theorem step295515 : Forces 13 101 13 [1,3,0,8,0,10,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step373025 : Forces 13 101 14 [1,3,12,8,0,10,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step373026 : Forces 13 101 14 [1,3,12,8,13,10,0,6,5,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step373027 : Forces 13 101 14 [1,3,12,8,0,10,13,6,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step373028 : Forces 13 101 14 [1,3,12,8,0,10,0,6,5,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step295516 : Forces 13 101 13 [1,3,12,8,0,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373026⟩, True.intro⟩, step373027⟩, True.intro⟩, True.intro⟩, step373028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373029 : Forces 13 101 14 [1,3,0,8,12,10,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416088 : Forces 13 101 15 [1,3,13,8,12,10,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416089 : Forces 13 101 15 [1,3,13,8,12,10,14,6,5,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step416090 : Forces 13 101 15 [1,3,13,8,12,10,0,6,5,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step373030 : Forces 13 101 14 [1,3,13,8,12,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416089⟩, True.intro⟩, True.intro⟩, step416090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416091 : Forces 13 101 15 [1,3,0,8,12,10,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416092 : Forces 13 101 15 [1,3,14,8,12,10,13,6,5,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step416093 : Forces 13 101 15 [1,3,0,8,12,10,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step373031 : Forces 13 101 14 [1,3,0,8,12,10,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373032 : Forces 13 101 14 [1,3,0,8,12,10,0,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step295517 : Forces 13 101 13 [1,3,0,8,12,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373031⟩, True.intro⟩, True.intro⟩, step373032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373033 : Forces 13 101 14 [1,3,0,8,0,10,12,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step416094 : Forces 13 101 15 [1,3,13,8,0,10,12,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step416095 : Forces 13 101 15 [1,3,13,8,14,10,12,6,5,0,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step416096 : Forces 13 101 15 [1,3,13,8,0,10,12,6,5,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step373034 : Forces 13 101 14 [1,3,13,8,0,10,12,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373035 : Forces 13 101 14 [1,3,0,8,13,10,12,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step373036 : Forces 13 101 14 [1,3,0,8,0,10,12,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step295518 : Forces 13 101 13 [1,3,0,8,0,10,12,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373034⟩, True.intro⟩, step373035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295519 : Forces 13 101 13 [1,3,0,8,0,10,0,6,5,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step204580 : Forces 13 101 12 [1,3,0,8,0,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295515 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295516⟩, True.intro⟩, step295517⟩, True.intro⟩, step295518⟩, True.intro⟩, True.intro⟩, step295519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129672 : Forces 13 101 11 [1,3,0,8,0,10,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204580
  decide +kernel

theorem step295520 : Forces 13 101 13 [1,3,0,8,0,0,10,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step295521 : Forces 13 101 13 [1,3,12,8,0,0,10,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step373037 : Forces 13 101 14 [1,3,0,8,12,0,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373038 : Forces 13 101 14 [1,3,13,8,12,0,10,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step416097 : Forces 13 101 15 [1,3,0,8,12,13,10,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416098 : Forces 13 101 15 [1,3,14,8,12,13,10,6,5,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step416099 : Forces 13 101 15 [1,3,0,8,12,13,10,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step373039 : Forces 13 101 14 [1,3,0,8,12,13,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373040 : Forces 13 101 14 [1,3,0,8,12,0,10,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295522 : Forces 13 101 13 [1,3,0,8,12,0,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373038⟩, True.intro⟩, True.intro⟩, step373039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373041 : Forces 13 101 14 [1,3,0,8,0,12,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373042 : Forces 13 101 14 [1,3,13,8,0,12,10,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step373043 : Forces 13 101 14 [1,3,0,8,13,12,10,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step373044 : Forces 13 101 14 [1,3,0,8,0,12,10,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step295523 : Forces 13 101 13 [1,3,0,8,0,12,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373042⟩, True.intro⟩, step373043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295524 : Forces 13 101 13 [1,3,0,8,0,0,10,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204581 : Forces 13 101 12 [1,3,0,8,0,0,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295521⟩, True.intro⟩, step295522⟩, step295523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129673 : Forces 13 101 11 [1,3,0,8,0,0,10,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204581
  decide +kernel

theorem step129674 : Forces 13 101 11 [1,3,0,8,0,0,0,6,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step71537 : Forces 13 101 10 [1,3,0,8,0,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step129669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129670⟩, True.intro⟩, step129671⟩, step129672⟩, step129673⟩, True.intro⟩, True.intro⟩, step129674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33302 : Forces 13 101 9 [1,3,0,8,0,0,0,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71537
  decide +kernel

theorem step129675 : Forces 13 101 11 [1,3,0,0,8,0,0,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step129676 : Forces 13 101 11 [1,3,10,0,8,0,0,6,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step295525 : Forces 13 101 13 [1,3,0,10,8,0,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step373045 : Forces 13 101 14 [1,3,12,10,8,0,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step416100 : Forces 13 101 15 [1,3,12,10,8,13,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416101 : Forces 13 101 15 [1,3,12,10,8,13,14,6,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step416102 : Forces 13 101 15 [1,3,12,10,8,13,0,6,5,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step373046 : Forces 13 101 14 [1,3,12,10,8,13,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416101⟩, True.intro⟩, True.intro⟩, step416102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416103 : Forces 13 101 15 [1,3,12,10,8,0,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step416104 : Forces 13 101 15 [1,3,12,10,8,14,13,6,5,0,7,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step416105 : Forces 13 101 15 [1,3,12,10,8,0,13,6,5,14,7,2] [] Required := by
  refine collision 0 4 8 11 26 ?_
  decide +kernel

theorem step373047 : Forces 13 101 14 [1,3,12,10,8,0,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373048 : Forces 13 101 14 [1,3,12,10,8,0,0,6,5,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step295526 : Forces 13 101 13 [1,3,12,10,8,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373046⟩, step373047⟩, True.intro⟩, True.intro⟩, step373048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373049 : Forces 13 101 14 [1,3,0,10,8,12,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416106 : Forces 13 101 15 [1,3,13,10,8,12,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416107 : Forces 13 101 15 [1,3,13,10,8,12,14,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step416108 : Forces 13 101 15 [1,3,13,10,8,12,0,6,5,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step373050 : Forces 13 101 14 [1,3,13,10,8,12,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416107⟩, True.intro⟩, True.intro⟩, step416108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416109 : Forces 13 101 15 [1,3,0,10,8,12,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416110 : Forces 13 101 15 [1,3,14,10,8,12,13,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step416111 : Forces 13 101 15 [1,3,0,10,8,12,13,6,5,14,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step373051 : Forces 13 101 14 [1,3,0,10,8,12,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373052 : Forces 13 101 14 [1,3,0,10,8,12,0,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step295527 : Forces 13 101 13 [1,3,0,10,8,12,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373051⟩, True.intro⟩, True.intro⟩, step373052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295528 : Forces 13 101 13 [1,3,0,10,8,0,12,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step295529 : Forces 13 101 13 [1,3,0,10,8,0,0,6,5,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step204582 : Forces 13 101 12 [1,3,0,10,8,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295526⟩, True.intro⟩, True.intro⟩, step295527⟩, step295528⟩, True.intro⟩, True.intro⟩, step295529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129677 : Forces 13 101 11 [1,3,0,10,8,0,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204582
  decide +kernel

theorem step295530 : Forces 13 101 13 [1,3,0,0,8,10,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step373053 : Forces 13 101 14 [1,3,12,0,8,10,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step416112 : Forces 13 101 15 [1,3,12,13,8,10,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416113 : Forces 13 101 15 [1,3,12,13,8,10,14,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step416114 : Forces 13 101 15 [1,3,12,13,8,10,0,6,5,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step373054 : Forces 13 101 14 [1,3,12,13,8,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416113⟩, True.intro⟩, True.intro⟩, step416114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416115 : Forces 13 101 15 [1,3,12,0,8,10,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step416116 : Forces 13 101 15 [1,3,12,14,8,10,13,6,5,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step416117 : Forces 13 101 15 [1,3,12,0,8,10,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step373055 : Forces 13 101 14 [1,3,12,0,8,10,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373056 : Forces 13 101 14 [1,3,12,0,8,10,0,6,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step295531 : Forces 13 101 13 [1,3,12,0,8,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373054⟩, True.intro⟩, True.intro⟩, step373055⟩, True.intro⟩, True.intro⟩, step373056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373057 : Forces 13 101 14 [1,3,0,12,8,10,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416118 : Forces 13 101 15 [1,3,13,12,8,10,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416119 : Forces 13 101 15 [1,3,13,12,8,10,14,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step416120 : Forces 13 101 15 [1,3,13,12,8,10,0,6,5,14,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step373058 : Forces 13 101 14 [1,3,13,12,8,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416119⟩, True.intro⟩, True.intro⟩, step416120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416121 : Forces 13 101 15 [1,3,0,12,8,10,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416122 : Forces 13 101 15 [1,3,14,12,8,10,13,6,5,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step416123 : Forces 13 101 15 [1,3,0,12,8,10,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step373059 : Forces 13 101 14 [1,3,0,12,8,10,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373060 : Forces 13 101 14 [1,3,0,12,8,10,0,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295532 : Forces 13 101 13 [1,3,0,12,8,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373059⟩, True.intro⟩, True.intro⟩, step373060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295533 : Forces 13 101 13 [1,3,0,0,8,10,12,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295534 : Forces 13 101 13 [1,3,0,0,8,10,0,6,5,12,7,2] [] Required := by
  refine priced 7 [(1,p 0x1324e60e728d2c418820c2)] ?_
  decide +kernel

theorem step204583 : Forces 13 101 12 [1,3,0,0,8,10,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295531⟩, step295532⟩, True.intro⟩, True.intro⟩, step295533⟩, True.intro⟩, True.intro⟩, step295534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129678 : Forces 13 101 11 [1,3,0,0,8,10,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204583
  decide +kernel

theorem step295535 : Forces 13 101 13 [1,3,0,0,8,0,10,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step295536 : Forces 13 101 13 [1,3,12,0,8,0,10,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step373061 : Forces 13 101 14 [1,3,0,12,8,0,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step373062 : Forces 13 101 14 [1,3,13,12,8,0,10,6,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373063 : Forces 13 101 14 [1,3,0,12,8,13,10,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step373064 : Forces 13 101 14 [1,3,0,12,8,0,10,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step295537 : Forces 13 101 13 [1,3,0,12,8,0,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373062⟩, True.intro⟩, True.intro⟩, step373063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373065 : Forces 13 101 14 [1,3,0,0,8,12,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373066 : Forces 13 101 14 [1,3,13,0,8,12,10,6,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373067 : Forces 13 101 14 [1,3,0,13,8,12,10,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step373068 : Forces 13 101 14 [1,3,0,0,8,12,10,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step295538 : Forces 13 101 13 [1,3,0,0,8,12,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373066⟩, step373067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295539 : Forces 13 101 13 [1,3,0,0,8,0,10,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204584 : Forces 13 101 12 [1,3,0,0,8,0,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295536⟩, step295537⟩, True.intro⟩, step295538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129679 : Forces 13 101 11 [1,3,0,0,8,0,10,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204584
  decide +kernel

theorem step129680 : Forces 13 101 11 [1,3,0,0,8,0,0,6,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step71538 : Forces 13 101 10 [1,3,0,0,8,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step129675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129676⟩, step129677⟩, True.intro⟩, step129678⟩, step129679⟩, True.intro⟩, True.intro⟩, step129680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33303 : Forces 13 101 9 [1,3,0,0,8,0,0,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71538
  decide +kernel

theorem step129681 : Forces 13 101 11 [1,3,0,0,0,8,0,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step129682 : Forces 13 101 11 [1,3,10,0,0,8,0,6,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step295540 : Forces 13 101 13 [1,3,0,10,0,8,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step373069 : Forces 13 101 14 [1,3,12,10,0,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step416124 : Forces 13 101 15 [1,3,12,10,13,8,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416125 : Forces 13 101 15 [1,3,12,10,13,8,14,6,5,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step416126 : Forces 13 101 15 [1,3,12,10,13,8,0,6,5,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step373070 : Forces 13 101 14 [1,3,12,10,13,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416125⟩, True.intro⟩, True.intro⟩, step416126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416127 : Forces 13 101 15 [1,3,12,10,0,8,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step416128 : Forces 13 101 15 [1,3,12,10,14,8,13,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step416129 : Forces 13 101 15 [1,3,12,10,0,8,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step373071 : Forces 13 101 14 [1,3,12,10,0,8,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373072 : Forces 13 101 14 [1,3,12,10,0,8,0,6,5,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step295541 : Forces 13 101 13 [1,3,12,10,0,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373070⟩, True.intro⟩, step373071⟩, True.intro⟩, True.intro⟩, step373072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373073 : Forces 13 101 14 [1,3,0,10,12,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416130 : Forces 13 101 15 [1,3,13,10,12,8,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416131 : Forces 13 101 15 [1,3,13,10,12,8,14,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step416132 : Forces 13 101 15 [1,3,13,10,12,8,0,6,5,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step373074 : Forces 13 101 14 [1,3,13,10,12,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416131⟩, True.intro⟩, True.intro⟩, step416132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416133 : Forces 13 101 15 [1,3,0,10,12,8,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416134 : Forces 13 101 15 [1,3,14,10,12,8,13,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step416135 : Forces 13 101 15 [1,3,0,10,12,8,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step373075 : Forces 13 101 14 [1,3,0,10,12,8,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373076 : Forces 13 101 14 [1,3,0,10,12,8,0,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step295542 : Forces 13 101 13 [1,3,0,10,12,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373074⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373075⟩, True.intro⟩, True.intro⟩, step373076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373077 : Forces 13 101 14 [1,3,0,10,0,8,12,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373078 : Forces 13 101 14 [1,3,13,10,0,8,12,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step373079 : Forces 13 101 14 [1,3,0,10,13,8,12,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step373080 : Forces 13 101 14 [1,3,0,10,0,8,12,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step295543 : Forces 13 101 13 [1,3,0,10,0,8,12,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373078⟩, True.intro⟩, step373079⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295544 : Forces 13 101 13 [1,3,0,10,0,8,0,6,5,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step204585 : Forces 13 101 12 [1,3,0,10,0,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295541⟩, True.intro⟩, step295542⟩, True.intro⟩, step295543⟩, True.intro⟩, True.intro⟩, step295544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129683 : Forces 13 101 11 [1,3,0,10,0,8,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204585
  decide +kernel

theorem step295545 : Forces 13 101 13 [1,3,0,0,10,8,0,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step373081 : Forces 13 101 14 [1,3,12,0,10,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step416136 : Forces 13 101 15 [1,3,12,13,10,8,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416137 : Forces 13 101 15 [1,3,12,13,10,8,14,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step416138 : Forces 13 101 15 [1,3,12,13,10,8,0,6,5,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step373082 : Forces 13 101 14 [1,3,12,13,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416137⟩, True.intro⟩, True.intro⟩, step416138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416139 : Forces 13 101 15 [1,3,12,0,10,8,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step416140 : Forces 13 101 15 [1,3,12,14,10,8,13,6,5,0,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step416141 : Forces 13 101 15 [1,3,12,0,10,8,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step373083 : Forces 13 101 14 [1,3,12,0,10,8,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373084 : Forces 13 101 14 [1,3,12,0,10,8,0,6,5,13,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step295546 : Forces 13 101 13 [1,3,12,0,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step373082⟩, True.intro⟩, True.intro⟩, step373083⟩, True.intro⟩, True.intro⟩, step373084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373085 : Forces 13 101 14 [1,3,0,12,10,8,0,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step416142 : Forces 13 101 15 [1,3,13,12,10,8,0,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step416143 : Forces 13 101 15 [1,3,13,12,10,8,14,6,5,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step416144 : Forces 13 101 15 [1,3,13,12,10,8,0,6,5,14,7,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step373086 : Forces 13 101 14 [1,3,13,12,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416143⟩, True.intro⟩, True.intro⟩, step416144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416145 : Forces 13 101 15 [1,3,0,12,10,8,13,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416146 : Forces 13 101 15 [1,3,14,12,10,8,13,6,5,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step416147 : Forces 13 101 15 [1,3,0,12,10,8,13,6,5,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step373087 : Forces 13 101 14 [1,3,0,12,10,8,13,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373088 : Forces 13 101 14 [1,3,0,12,10,8,0,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step295547 : Forces 13 101 13 [1,3,0,12,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373087⟩, True.intro⟩, True.intro⟩, step373088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295548 : Forces 13 101 13 [1,3,0,0,10,8,12,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step295549 : Forces 13 101 13 [1,3,0,0,10,8,0,6,5,12,7,2] [] Required := by
  refine priced 7 [(1,p 0x1324e60e728d2c418820c2)] ?_
  decide +kernel

theorem step204586 : Forces 13 101 12 [1,3,0,0,10,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295546⟩, step295547⟩, True.intro⟩, True.intro⟩, step295548⟩, True.intro⟩, True.intro⟩, step295549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129684 : Forces 13 101 11 [1,3,0,0,10,8,0,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204586
  decide +kernel

theorem step295550 : Forces 13 101 13 [1,3,0,0,0,8,10,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step295551 : Forces 13 101 13 [1,3,12,0,0,8,10,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step373089 : Forces 13 101 14 [1,3,0,12,0,8,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373090 : Forces 13 101 14 [1,3,13,12,0,8,10,6,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step373091 : Forces 13 101 14 [1,3,0,12,13,8,10,6,5,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step373092 : Forces 13 101 14 [1,3,0,12,0,8,10,6,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step295552 : Forces 13 101 13 [1,3,0,12,0,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373090⟩, True.intro⟩, step373091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373093 : Forces 13 101 14 [1,3,0,0,12,8,10,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373094 : Forces 13 101 14 [1,3,13,0,12,8,10,6,5,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step416148 : Forces 13 101 15 [1,3,0,13,12,8,10,6,5,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step416149 : Forces 13 101 15 [1,3,14,13,12,8,10,6,5,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step416150 : Forces 13 101 15 [1,3,0,13,12,8,10,6,5,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step373095 : Forces 13 101 14 [1,3,0,13,12,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step416148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373096 : Forces 13 101 14 [1,3,0,0,12,8,10,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step295553 : Forces 13 101 13 [1,3,0,0,12,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373094⟩, step373095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295554 : Forces 13 101 13 [1,3,0,0,0,8,10,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step204587 : Forces 13 101 12 [1,3,0,0,0,8,10,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295551⟩, step295552⟩, step295553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295554⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129685 : Forces 13 101 11 [1,3,0,0,0,8,10,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204587
  decide +kernel

theorem step129686 : Forces 13 101 11 [1,3,0,0,0,8,0,6,5,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step71539 : Forces 13 101 10 [1,3,0,0,0,8,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step129681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129682⟩, step129683⟩, step129684⟩, True.intro⟩, step129685⟩, True.intro⟩, True.intro⟩, step129686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33304 : Forces 13 101 9 [1,3,0,0,0,8,0,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71539
  decide +kernel

theorem step129687 : Forces 13 101 11 [1,3,0,0,0,0,8,6,5,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step129688 : Forces 13 101 11 [1,3,10,0,0,0,8,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step295555 : Forces 13 101 13 [1,3,0,10,0,0,8,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step295556 : Forces 13 101 13 [1,3,12,10,0,0,8,6,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step373097 : Forces 13 101 14 [1,3,0,10,12,0,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step437124 : Forces 13 101 16 [1,3,13,10,12,0,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437125 : Forces 13 101 16 [1,3,13,10,12,15,8,6,5,0,7,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step437126 : Forces 13 101 16 [1,3,13,10,12,0,8,6,5,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step416151 : Forces 13 101 15 [1,3,13,10,12,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373098 : Forces 13 101 14 [1,3,13,10,12,0,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416151
  decide +kernel

theorem step437127 : Forces 13 101 16 [1,3,0,10,12,13,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437128 : Forces 13 101 16 [1,3,15,10,12,13,8,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437129 : Forces 13 101 16 [1,3,0,10,12,13,8,6,5,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step416152 : Forces 13 101 15 [1,3,0,10,12,13,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373099 : Forces 13 101 14 [1,3,0,10,12,13,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416152
  decide +kernel

theorem step373100 : Forces 13 101 14 [1,3,0,10,12,0,8,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step295557 : Forces 13 101 13 [1,3,0,10,12,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373098⟩, True.intro⟩, True.intro⟩, step373099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373101 : Forces 13 101 14 [1,3,0,10,0,12,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373102 : Forces 13 101 14 [1,3,13,10,0,12,8,6,5,0,7,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step437130 : Forces 13 101 16 [1,3,0,10,13,12,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437131 : Forces 13 101 16 [1,3,15,10,13,12,8,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437132 : Forces 13 101 16 [1,3,0,10,13,12,8,6,5,15,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step416153 : Forces 13 101 15 [1,3,0,10,13,12,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373103 : Forces 13 101 14 [1,3,0,10,13,12,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416153
  decide +kernel

theorem step373104 : Forces 13 101 14 [1,3,0,10,0,12,8,6,5,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step295558 : Forces 13 101 13 [1,3,0,10,0,12,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373102⟩, True.intro⟩, step373103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295559 : Forces 13 101 13 [1,3,0,10,0,0,8,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step204588 : Forces 13 101 12 [1,3,0,10,0,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295556⟩, True.intro⟩, step295557⟩, step295558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129689 : Forces 13 101 11 [1,3,0,10,0,0,8,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204588
  decide +kernel

theorem step295560 : Forces 13 101 13 [1,3,0,0,10,0,8,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step295561 : Forces 13 101 13 [1,3,12,0,10,0,8,6,5,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468a41852082902),(1,p 0x63182108)] ?_
  decide +kernel

theorem step373105 : Forces 13 101 14 [1,3,0,12,10,0,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step437133 : Forces 13 101 16 [1,3,13,12,10,0,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step437134 : Forces 13 101 16 [1,3,13,12,10,15,8,6,5,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step437135 : Forces 13 101 16 [1,3,13,12,10,0,8,6,5,15,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step416154 : Forces 13 101 15 [1,3,13,12,10,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437134⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373106 : Forces 13 101 14 [1,3,13,12,10,0,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416154
  decide +kernel

theorem step373107 : Forces 13 101 14 [1,3,0,12,10,13,8,6,5,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step373108 : Forces 13 101 14 [1,3,0,12,10,0,8,6,5,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step295562 : Forces 13 101 13 [1,3,0,12,10,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373106⟩, True.intro⟩, True.intro⟩, step373107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373109 : Forces 13 101 14 [1,3,0,0,10,12,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step437136 : Forces 13 101 16 [1,3,13,0,10,12,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step437137 : Forces 13 101 16 [1,3,13,15,10,12,8,6,5,0,7,2] [] Required := by
  refine collision 1 4 5 9 31 ?_
  decide +kernel

theorem step437138 : Forces 13 101 16 [1,3,13,0,10,12,8,6,5,15,7,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step416155 : Forces 13 101 15 [1,3,13,0,10,12,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step437137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373110 : Forces 13 101 14 [1,3,13,0,10,12,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416155
  decide +kernel

theorem step373111 : Forces 13 101 14 [1,3,0,13,10,12,8,6,5,0,7,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step373112 : Forces 13 101 14 [1,3,0,0,10,12,8,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step295563 : Forces 13 101 13 [1,3,0,0,10,12,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373110⟩, step373111⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295564 : Forces 13 101 13 [1,3,0,0,10,0,8,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step204589 : Forces 13 101 12 [1,3,0,0,10,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295561⟩, step295562⟩, True.intro⟩, step295563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129690 : Forces 13 101 11 [1,3,0,0,10,0,8,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204589
  decide +kernel

theorem step295565 : Forces 13 101 13 [1,3,0,0,0,10,8,6,5,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step295566 : Forces 13 101 13 [1,3,12,0,0,10,8,6,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a162108)] ?_
  decide +kernel

theorem step373113 : Forces 13 101 14 [1,3,0,12,0,10,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step373114 : Forces 13 101 14 [1,3,13,12,0,10,8,6,5,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step437139 : Forces 13 101 16 [1,3,0,12,13,10,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437140 : Forces 13 101 16 [1,3,15,12,13,10,8,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437141 : Forces 13 101 16 [1,3,0,12,13,10,8,6,5,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step416156 : Forces 13 101 15 [1,3,0,12,13,10,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373115 : Forces 13 101 14 [1,3,0,12,13,10,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416156
  decide +kernel

theorem step373116 : Forces 13 101 14 [1,3,0,12,0,10,8,6,5,13,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step295567 : Forces 13 101 13 [1,3,0,12,0,10,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373114⟩, True.intro⟩, step373115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373117 : Forces 13 101 14 [1,3,0,0,12,10,8,6,5,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step373118 : Forces 13 101 14 [1,3,13,0,12,10,8,6,5,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step437142 : Forces 13 101 16 [1,3,0,13,12,10,8,6,5,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step437143 : Forces 13 101 16 [1,3,15,13,12,10,8,6,5,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step437144 : Forces 13 101 16 [1,3,0,13,12,10,8,6,5,15,7,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step416157 : Forces 13 101 15 [1,3,0,13,12,10,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step437142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step373119 : Forces 13 101 14 [1,3,0,13,12,10,8,6,5,0,7,2] [] Required := by
  refine advance 6 8 ?_ step416157
  decide +kernel

theorem step373120 : Forces 13 101 14 [1,3,0,0,12,10,8,6,5,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step295568 : Forces 13 101 13 [1,3,0,0,12,10,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step373117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373118⟩, step373119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step373120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step295569 : Forces 13 101 13 [1,3,0,0,0,10,8,6,5,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step204590 : Forces 13 101 12 [1,3,0,0,0,10,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step295565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step295566⟩, step295567⟩, step295568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step295569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step129691 : Forces 13 101 11 [1,3,0,0,0,10,8,6,5,0,7,2] [] Required := by
  refine advance 7 9 ?_ step204590
  decide +kernel

theorem step129692 : Forces 13 101 11 [1,3,0,0,0,0,8,6,5,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step71540 : Forces 13 101 10 [1,3,0,0,0,0,8,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step129687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step129688⟩, step129689⟩, step129690⟩, step129691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step129692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33305 : Forces 13 101 9 [1,3,0,0,0,0,8,6,5,0,7,2] [] Required := by
  refine advance 10 12 ?_ step71540
  decide +kernel

theorem step33306 : Forces 13 101 9 [1,3,0,0,0,0,0,6,5,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step14682 : Forces 13 101 8 [1,3,0,0,0,0,0,6,5,0,7,2] [] Required := by
  refine splitGap ?_ step33300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33301⟩, step33302⟩, step33303⟩, step33304⟩, step33305⟩, True.intro⟩, True.intro⟩, step33306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14683 : Forces 13 101 8 [1,3,0,0,0,0,0,0,5,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a18b4994d344f2c518828c2),(1,p 0x19316a18b4934d13cd24418820c2),(1,p 0xc98b51344f34b1c318818c2)] ?_
  decide +kernel

theorem step14684 : Forces 13 101 8 [1,3,7,0,0,0,0,0,5,6,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

end Pure13L101

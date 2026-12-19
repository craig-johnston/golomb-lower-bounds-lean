import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33007 : Forces 13 101 9 [1,3,0,0,0,0,0,5,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c52462904d344f2c518828c2),(1,p 0x3262924d13cd24418820c2),(1,p 0x629444f34b1c318818c2)] ?_
  decide +kernel

theorem step33008 : Forces 13 101 9 [1,3,8,0,0,0,0,5,6,0,7,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step128529 : Forces 13 101 11 [1,3,0,8,0,0,0,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step128530 : Forces 13 101 11 [1,3,10,8,0,0,0,5,6,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134cf18a40a51852882942),(1,p 0x79a294a),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step293740 : Forces 13 101 13 [1,3,0,8,10,0,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step372080 : Forces 13 101 14 [1,3,12,8,10,0,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step372081 : Forces 13 101 14 [1,3,12,8,10,13,0,5,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step372082 : Forces 13 101 14 [1,3,12,8,10,0,13,5,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372083 : Forces 13 101 14 [1,3,12,8,10,0,0,5,6,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step293741 : Forces 13 101 13 [1,3,12,8,10,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372081⟩, step372082⟩, True.intro⟩, True.intro⟩, step372083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372084 : Forces 13 101 14 [1,3,0,8,10,12,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415606 : Forces 13 101 15 [1,3,13,8,10,12,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415607 : Forces 13 101 15 [1,3,13,8,10,12,14,5,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step415608 : Forces 13 101 15 [1,3,13,8,10,12,0,5,6,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step372085 : Forces 13 101 14 [1,3,13,8,10,12,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415607⟩, True.intro⟩, True.intro⟩, step415608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372086 : Forces 13 101 14 [1,3,0,8,10,12,13,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step372087 : Forces 13 101 14 [1,3,0,8,10,12,0,5,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step293742 : Forces 13 101 13 [1,3,0,8,10,12,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372086⟩, True.intro⟩, True.intro⟩, step372087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372088 : Forces 13 101 14 [1,3,0,8,10,0,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372089 : Forces 13 101 14 [1,3,13,8,10,0,12,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372090 : Forces 13 101 14 [1,3,0,8,10,13,12,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step372091 : Forces 13 101 14 [1,3,0,8,10,0,12,5,6,13,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x44731431882c418820c2),(1428,p 0x318c)] ?_
  decide +kernel

theorem step293743 : Forces 13 101 13 [1,3,0,8,10,0,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372089⟩, True.intro⟩, True.intro⟩, step372090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372091⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293744 : Forces 13 101 13 [1,3,0,8,10,0,0,5,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step202996 : Forces 13 101 12 [1,3,0,8,10,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293741⟩, True.intro⟩, True.intro⟩, step293742⟩, step293743⟩, True.intro⟩, True.intro⟩, step293744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128531 : Forces 13 101 11 [1,3,0,8,10,0,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step202996
  decide +kernel

theorem step293745 : Forces 13 101 13 [1,3,0,8,0,10,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372092 : Forces 13 101 14 [1,3,12,8,0,10,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step372093 : Forces 13 101 14 [1,3,12,8,13,10,0,5,6,0,7,2] [] Required := by
  refine collision 1 4 4 6 23 ?_
  decide +kernel

theorem step372094 : Forces 13 101 14 [1,3,12,8,0,10,13,5,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step372095 : Forces 13 101 14 [1,3,12,8,0,10,0,5,6,13,7,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step293746 : Forces 13 101 13 [1,3,12,8,0,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372093⟩, True.intro⟩, step372094⟩, True.intro⟩, True.intro⟩, step372095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372096 : Forces 13 101 14 [1,3,0,8,12,10,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415609 : Forces 13 101 15 [1,3,13,8,12,10,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415610 : Forces 13 101 15 [1,3,13,8,12,10,14,5,6,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step415611 : Forces 13 101 15 [1,3,13,8,12,10,0,5,6,14,7,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step372097 : Forces 13 101 14 [1,3,13,8,12,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415610⟩, True.intro⟩, True.intro⟩, step415611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415612 : Forces 13 101 15 [1,3,0,8,12,10,13,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415613 : Forces 13 101 15 [1,3,14,8,12,10,13,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415614 : Forces 13 101 15 [1,3,0,8,12,10,13,5,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372098 : Forces 13 101 14 [1,3,0,8,12,10,13,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372099 : Forces 13 101 14 [1,3,0,8,12,10,0,5,6,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step293747 : Forces 13 101 13 [1,3,0,8,12,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372098⟩, True.intro⟩, True.intro⟩, step372099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372100 : Forces 13 101 14 [1,3,0,8,0,10,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372101 : Forces 13 101 14 [1,3,13,8,0,10,12,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372102 : Forces 13 101 14 [1,3,0,8,13,10,12,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step372103 : Forces 13 101 14 [1,3,0,8,0,10,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step293748 : Forces 13 101 13 [1,3,0,8,0,10,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372101⟩, True.intro⟩, step372102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293749 : Forces 13 101 13 [1,3,0,8,0,10,0,5,6,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step202997 : Forces 13 101 12 [1,3,0,8,0,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293746⟩, True.intro⟩, step293747⟩, True.intro⟩, step293748⟩, True.intro⟩, True.intro⟩, step293749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128532 : Forces 13 101 11 [1,3,0,8,0,10,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step202997
  decide +kernel

theorem step293750 : Forces 13 101 13 [1,3,0,8,0,0,10,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293751 : Forces 13 101 13 [1,3,12,8,0,0,10,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372104 : Forces 13 101 14 [1,3,0,8,12,0,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372105 : Forces 13 101 14 [1,3,13,8,12,0,10,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step415615 : Forces 13 101 15 [1,3,0,8,12,13,10,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415616 : Forces 13 101 15 [1,3,14,8,12,13,10,5,6,0,7,2] [] Required := by
  refine collision 2 5 5 9 34 ?_
  decide +kernel

theorem step415617 : Forces 13 101 15 [1,3,0,8,12,13,10,5,6,14,7,2] [] Required := by
  refine collision 5 7 9 12 23 ?_
  decide +kernel

theorem step372106 : Forces 13 101 14 [1,3,0,8,12,13,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372107 : Forces 13 101 14 [1,3,0,8,12,0,10,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293752 : Forces 13 101 13 [1,3,0,8,12,0,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372105⟩, True.intro⟩, True.intro⟩, step372106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372108 : Forces 13 101 14 [1,3,0,8,0,12,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372109 : Forces 13 101 14 [1,3,13,8,0,12,10,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step372110 : Forces 13 101 14 [1,3,0,8,13,12,10,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step372111 : Forces 13 101 14 [1,3,0,8,0,12,10,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step293753 : Forces 13 101 13 [1,3,0,8,0,12,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372109⟩, True.intro⟩, step372110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293754 : Forces 13 101 13 [1,3,0,8,0,0,10,5,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step202998 : Forces 13 101 12 [1,3,0,8,0,0,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293751⟩, True.intro⟩, step293752⟩, step293753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128533 : Forces 13 101 11 [1,3,0,8,0,0,10,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step202998
  decide +kernel

theorem step128534 : Forces 13 101 11 [1,3,0,8,0,0,0,5,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step70805 : Forces 13 101 10 [1,3,0,8,0,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step128529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128530⟩, True.intro⟩, step128531⟩, step128532⟩, step128533⟩, True.intro⟩, True.intro⟩, step128534⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33009 : Forces 13 101 9 [1,3,0,8,0,0,0,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70805
  decide +kernel

theorem step128535 : Forces 13 101 11 [1,3,0,0,8,0,0,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step128536 : Forces 13 101 11 [1,3,10,0,8,0,0,5,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step293755 : Forces 13 101 13 [1,3,0,10,8,0,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step372112 : Forces 13 101 14 [1,3,12,10,8,0,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step415618 : Forces 13 101 15 [1,3,12,10,8,13,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415619 : Forces 13 101 15 [1,3,12,10,8,13,14,5,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step415620 : Forces 13 101 15 [1,3,12,10,8,13,0,5,6,14,7,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step372113 : Forces 13 101 14 [1,3,12,10,8,13,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415619⟩, True.intro⟩, True.intro⟩, step415620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372114 : Forces 13 101 14 [1,3,12,10,8,0,13,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step372115 : Forces 13 101 14 [1,3,12,10,8,0,0,5,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step293756 : Forces 13 101 13 [1,3,12,10,8,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372113⟩, step372114⟩, True.intro⟩, True.intro⟩, step372115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372116 : Forces 13 101 14 [1,3,0,10,8,12,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415621 : Forces 13 101 15 [1,3,13,10,8,12,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415622 : Forces 13 101 15 [1,3,13,10,8,12,14,5,6,0,7,2] [] Required := by
  refine collision 2 5 5 8 31 ?_
  decide +kernel

theorem step415623 : Forces 13 101 15 [1,3,13,10,8,12,0,5,6,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step372117 : Forces 13 101 14 [1,3,13,10,8,12,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415622⟩, True.intro⟩, True.intro⟩, step415623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372118 : Forces 13 101 14 [1,3,0,10,8,12,13,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step372119 : Forces 13 101 14 [1,3,0,10,8,12,0,5,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step293757 : Forces 13 101 13 [1,3,0,10,8,12,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372118⟩, True.intro⟩, True.intro⟩, step372119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372120 : Forces 13 101 14 [1,3,0,10,8,0,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372121 : Forces 13 101 14 [1,3,13,10,8,0,12,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415624 : Forces 13 101 15 [1,3,0,10,8,13,12,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415625 : Forces 13 101 15 [1,3,14,10,8,13,12,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415626 : Forces 13 101 15 [1,3,0,10,8,13,12,5,6,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step372122 : Forces 13 101 14 [1,3,0,10,8,13,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372123 : Forces 13 101 14 [1,3,0,10,8,0,12,5,6,13,7,2] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step293758 : Forces 13 101 13 [1,3,0,10,8,0,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372121⟩, True.intro⟩, True.intro⟩, step372122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293759 : Forces 13 101 13 [1,3,0,10,8,0,0,5,6,12,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step202999 : Forces 13 101 12 [1,3,0,10,8,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293756⟩, True.intro⟩, True.intro⟩, step293757⟩, step293758⟩, True.intro⟩, True.intro⟩, step293759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128537 : Forces 13 101 11 [1,3,0,10,8,0,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step202999
  decide +kernel

theorem step293760 : Forces 13 101 13 [1,3,0,0,8,10,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step372124 : Forces 13 101 14 [1,3,12,0,8,10,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step415627 : Forces 13 101 15 [1,3,12,13,8,10,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415628 : Forces 13 101 15 [1,3,12,13,8,10,14,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415629 : Forces 13 101 15 [1,3,12,13,8,10,0,5,6,14,7,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step372125 : Forces 13 101 14 [1,3,12,13,8,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415628⟩, True.intro⟩, True.intro⟩, step415629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372126 : Forces 13 101 14 [1,3,12,0,8,10,13,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step415630 : Forces 13 101 15 [1,3,12,0,8,10,0,5,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step415631 : Forces 13 101 15 [1,3,12,14,8,10,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step415632 : Forces 13 101 15 [1,3,12,0,8,10,14,5,6,13,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step372127 : Forces 13 101 14 [1,3,12,0,8,10,0,5,6,13,7,2] [] Required := by
  refine splitGap ?_ step415630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415631⟩, True.intro⟩, True.intro⟩, step415632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293761 : Forces 13 101 13 [1,3,12,0,8,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372125⟩, True.intro⟩, True.intro⟩, step372126⟩, True.intro⟩, True.intro⟩, step372127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372128 : Forces 13 101 14 [1,3,0,12,8,10,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415633 : Forces 13 101 15 [1,3,13,12,8,10,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415634 : Forces 13 101 15 [1,3,13,12,8,10,14,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415635 : Forces 13 101 15 [1,3,13,12,8,10,0,5,6,14,7,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step372129 : Forces 13 101 14 [1,3,13,12,8,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415634⟩, True.intro⟩, True.intro⟩, step415635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372130 : Forces 13 101 14 [1,3,0,12,8,10,13,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step372131 : Forces 13 101 14 [1,3,0,12,8,10,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293762 : Forces 13 101 13 [1,3,0,12,8,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372130⟩, True.intro⟩, True.intro⟩, step372131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372132 : Forces 13 101 14 [1,3,0,0,8,10,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372133 : Forces 13 101 14 [1,3,13,0,8,10,12,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step415636 : Forces 13 101 15 [1,3,0,13,8,10,12,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415637 : Forces 13 101 15 [1,3,14,13,8,10,12,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415638 : Forces 13 101 15 [1,3,0,13,8,10,12,5,6,14,7,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step372134 : Forces 13 101 14 [1,3,0,13,8,10,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415637⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372135 : Forces 13 101 14 [1,3,0,0,8,10,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step293763 : Forces 13 101 13 [1,3,0,0,8,10,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372133⟩, step372134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293764 : Forces 13 101 13 [1,3,0,0,8,10,0,5,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203000 : Forces 13 101 12 [1,3,0,0,8,10,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293761⟩, step293762⟩, True.intro⟩, True.intro⟩, step293763⟩, True.intro⟩, True.intro⟩, step293764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128538 : Forces 13 101 11 [1,3,0,0,8,10,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203000
  decide +kernel

theorem step293765 : Forces 13 101 13 [1,3,0,0,8,0,10,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step293766 : Forces 13 101 13 [1,3,12,0,8,0,10,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372136 : Forces 13 101 14 [1,3,0,12,8,0,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step415639 : Forces 13 101 15 [1,3,13,12,8,0,10,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step415640 : Forces 13 101 15 [1,3,13,12,8,14,10,5,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step415641 : Forces 13 101 15 [1,3,13,12,8,0,10,5,6,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step372137 : Forces 13 101 14 [1,3,13,12,8,0,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372138 : Forces 13 101 14 [1,3,0,12,8,13,10,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step372139 : Forces 13 101 14 [1,3,0,12,8,0,10,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step293767 : Forces 13 101 13 [1,3,0,12,8,0,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372137⟩, True.intro⟩, True.intro⟩, step372138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372140 : Forces 13 101 14 [1,3,0,0,8,12,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415642 : Forces 13 101 15 [1,3,13,0,8,12,10,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415643 : Forces 13 101 15 [1,3,13,14,8,12,10,5,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step415644 : Forces 13 101 15 [1,3,13,0,8,12,10,5,6,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step372141 : Forces 13 101 14 [1,3,13,0,8,12,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372142 : Forces 13 101 14 [1,3,0,13,8,12,10,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step372143 : Forces 13 101 14 [1,3,0,0,8,12,10,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step293768 : Forces 13 101 13 [1,3,0,0,8,12,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372141⟩, step372142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293769 : Forces 13 101 13 [1,3,0,0,8,0,10,5,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step203001 : Forces 13 101 12 [1,3,0,0,8,0,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293766⟩, step293767⟩, True.intro⟩, step293768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128539 : Forces 13 101 11 [1,3,0,0,8,0,10,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203001
  decide +kernel

theorem step128540 : Forces 13 101 11 [1,3,0,0,8,0,0,5,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step70806 : Forces 13 101 10 [1,3,0,0,8,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step128535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128536⟩, step128537⟩, True.intro⟩, step128538⟩, step128539⟩, True.intro⟩, True.intro⟩, step128540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33010 : Forces 13 101 9 [1,3,0,0,8,0,0,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70806
  decide +kernel

theorem step128541 : Forces 13 101 11 [1,3,0,0,0,8,0,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128542 : Forces 13 101 11 [1,3,10,0,0,8,0,5,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step293770 : Forces 13 101 13 [1,3,0,10,0,8,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372144 : Forces 13 101 14 [1,3,12,10,0,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step415645 : Forces 13 101 15 [1,3,12,10,13,8,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415646 : Forces 13 101 15 [1,3,12,10,13,8,14,5,6,0,7,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step415647 : Forces 13 101 15 [1,3,12,10,13,8,0,5,6,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step372145 : Forces 13 101 14 [1,3,12,10,13,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415646⟩, True.intro⟩, True.intro⟩, step415647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372146 : Forces 13 101 14 [1,3,12,10,0,8,13,5,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step372147 : Forces 13 101 14 [1,3,12,10,0,8,0,5,6,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step293771 : Forces 13 101 13 [1,3,12,10,0,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372145⟩, True.intro⟩, step372146⟩, True.intro⟩, True.intro⟩, step372147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372148 : Forces 13 101 14 [1,3,0,10,12,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415648 : Forces 13 101 15 [1,3,13,10,12,8,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415649 : Forces 13 101 15 [1,3,13,10,12,8,14,5,6,0,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step415650 : Forces 13 101 15 [1,3,13,10,12,8,0,5,6,14,7,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step372149 : Forces 13 101 14 [1,3,13,10,12,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415649⟩, True.intro⟩, True.intro⟩, step415650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415651 : Forces 13 101 15 [1,3,0,10,12,8,13,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415652 : Forces 13 101 15 [1,3,14,10,12,8,13,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step415653 : Forces 13 101 15 [1,3,0,10,12,8,13,5,6,14,7,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step372150 : Forces 13 101 14 [1,3,0,10,12,8,13,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372151 : Forces 13 101 14 [1,3,0,10,12,8,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step293772 : Forces 13 101 13 [1,3,0,10,12,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372149⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372150⟩, True.intro⟩, True.intro⟩, step372151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372152 : Forces 13 101 14 [1,3,0,10,0,8,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372153 : Forces 13 101 14 [1,3,13,10,0,8,12,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step372154 : Forces 13 101 14 [1,3,0,10,13,8,12,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step372155 : Forces 13 101 14 [1,3,0,10,0,8,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step293773 : Forces 13 101 13 [1,3,0,10,0,8,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372153⟩, True.intro⟩, step372154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293774 : Forces 13 101 13 [1,3,0,10,0,8,0,5,6,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step203002 : Forces 13 101 12 [1,3,0,10,0,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293771⟩, True.intro⟩, step293772⟩, True.intro⟩, step293773⟩, True.intro⟩, True.intro⟩, step293774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128543 : Forces 13 101 11 [1,3,0,10,0,8,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203002
  decide +kernel

theorem step293775 : Forces 13 101 13 [1,3,0,0,10,8,0,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step372156 : Forces 13 101 14 [1,3,12,0,10,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step415654 : Forces 13 101 15 [1,3,12,13,10,8,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415655 : Forces 13 101 15 [1,3,12,13,10,8,14,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415656 : Forces 13 101 15 [1,3,12,13,10,8,0,5,6,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step372157 : Forces 13 101 14 [1,3,12,13,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415655⟩, True.intro⟩, True.intro⟩, step415656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372158 : Forces 13 101 14 [1,3,12,0,10,8,13,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step415657 : Forces 13 101 15 [1,3,12,0,10,8,0,5,6,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step415658 : Forces 13 101 15 [1,3,12,14,10,8,0,5,6,13,7,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step415659 : Forces 13 101 15 [1,3,12,0,10,8,14,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step372159 : Forces 13 101 14 [1,3,12,0,10,8,0,5,6,13,7,2] [] Required := by
  refine splitGap ?_ step415657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415658⟩, True.intro⟩, True.intro⟩, step415659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293776 : Forces 13 101 13 [1,3,12,0,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step372157⟩, True.intro⟩, True.intro⟩, step372158⟩, True.intro⟩, True.intro⟩, step372159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372160 : Forces 13 101 14 [1,3,0,12,10,8,0,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415660 : Forces 13 101 15 [1,3,13,12,10,8,0,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415661 : Forces 13 101 15 [1,3,13,12,10,8,14,5,6,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step415662 : Forces 13 101 15 [1,3,13,12,10,8,0,5,6,14,7,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step372161 : Forces 13 101 14 [1,3,13,12,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415661⟩, True.intro⟩, True.intro⟩, step415662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372162 : Forces 13 101 14 [1,3,0,12,10,8,13,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step372163 : Forces 13 101 14 [1,3,0,12,10,8,0,5,6,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step293777 : Forces 13 101 13 [1,3,0,12,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372162⟩, True.intro⟩, True.intro⟩, step372163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372164 : Forces 13 101 14 [1,3,0,0,10,8,12,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372165 : Forces 13 101 14 [1,3,13,0,10,8,12,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372166 : Forces 13 101 14 [1,3,0,13,10,8,12,5,6,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step372167 : Forces 13 101 14 [1,3,0,0,10,8,12,5,6,13,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step293778 : Forces 13 101 13 [1,3,0,0,10,8,12,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372165⟩, step372166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293779 : Forces 13 101 13 [1,3,0,0,10,8,0,5,6,12,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203003 : Forces 13 101 12 [1,3,0,0,10,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293776⟩, step293777⟩, True.intro⟩, True.intro⟩, step293778⟩, True.intro⟩, True.intro⟩, step293779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128544 : Forces 13 101 11 [1,3,0,0,10,8,0,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203003
  decide +kernel

theorem step293780 : Forces 13 101 13 [1,3,0,0,0,8,10,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step293781 : Forces 13 101 13 [1,3,12,0,0,8,10,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step372168 : Forces 13 101 14 [1,3,0,12,0,8,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372169 : Forces 13 101 14 [1,3,13,12,0,8,10,5,6,0,7,2] [] Required := by
  refine collision 0 4 5 9 29 ?_
  decide +kernel

theorem step372170 : Forces 13 101 14 [1,3,0,12,13,8,10,5,6,0,7,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step372171 : Forces 13 101 14 [1,3,0,12,0,8,10,5,6,13,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step293782 : Forces 13 101 13 [1,3,0,12,0,8,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372169⟩, True.intro⟩, step372170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372172 : Forces 13 101 14 [1,3,0,0,12,8,10,5,6,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step415663 : Forces 13 101 15 [1,3,13,0,12,8,10,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step415664 : Forces 13 101 15 [1,3,13,14,12,8,10,5,6,0,7,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step415665 : Forces 13 101 15 [1,3,13,0,12,8,10,5,6,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step372173 : Forces 13 101 14 [1,3,13,0,12,8,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step415664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415666 : Forces 13 101 15 [1,3,0,13,12,8,10,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415667 : Forces 13 101 15 [1,3,14,13,12,8,10,5,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step415668 : Forces 13 101 15 [1,3,0,13,12,8,10,5,6,14,7,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step372174 : Forces 13 101 14 [1,3,0,13,12,8,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415668⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372175 : Forces 13 101 14 [1,3,0,0,12,8,10,5,6,13,7,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step293783 : Forces 13 101 13 [1,3,0,0,12,8,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step372172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372173⟩, step372174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293784 : Forces 13 101 13 [1,3,0,0,0,8,10,5,6,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step203004 : Forces 13 101 12 [1,3,0,0,0,8,10,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293781⟩, step293782⟩, step293783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128545 : Forces 13 101 11 [1,3,0,0,0,8,10,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203004
  decide +kernel

theorem step128546 : Forces 13 101 11 [1,3,0,0,0,8,0,5,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70807 : Forces 13 101 10 [1,3,0,0,0,8,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step128541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128542⟩, step128543⟩, step128544⟩, True.intro⟩, step128545⟩, True.intro⟩, True.intro⟩, step128546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33011 : Forces 13 101 9 [1,3,0,0,0,8,0,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70807
  decide +kernel

theorem step128547 : Forces 13 101 11 [1,3,0,0,0,0,8,5,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step128548 : Forces 13 101 11 [1,3,10,0,0,0,8,5,6,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step293785 : Forces 13 101 13 [1,3,0,10,0,0,8,5,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step293786 : Forces 13 101 13 [1,3,12,10,0,0,8,5,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step293787 : Forces 13 101 13 [1,3,0,10,12,0,8,5,6,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520628e4c931439882c518828c2),(454,p 0xc98a48c520528e4c831431882c518828c2),(1818,p 0x631818c6)] ?_
  decide +kernel

theorem step415669 : Forces 13 101 15 [1,3,0,10,0,12,8,5,6,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step436992 : Forces 13 101 16 [1,3,14,10,0,12,8,5,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step436993 : Forces 13 101 16 [1,3,14,10,15,12,8,5,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step436994 : Forces 13 101 16 [1,3,14,10,0,12,8,5,6,15,7,2] [] Required := by
  refine collision 2 4 9 12 24 ?_
  decide +kernel

theorem step415670 : Forces 13 101 15 [1,3,14,10,0,12,8,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step436992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436995 : Forces 13 101 16 [1,3,0,10,14,12,8,5,6,0,7,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step436996 : Forces 13 101 16 [1,3,15,10,14,12,8,5,6,0,7,2] [] Required := by
  refine collision 0 3 6 9 19 ?_
  decide +kernel

theorem step436997 : Forces 13 101 16 [1,3,0,10,14,12,8,5,6,15,7,2] [] Required := by
  refine collision 3 5 9 12 24 ?_
  decide +kernel

theorem step415671 : Forces 13 101 15 [1,3,0,10,14,12,8,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step436995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415672 : Forces 13 101 15 [1,3,0,10,0,12,8,5,6,14,7,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step372176 : Forces 13 101 14 [1,3,0,10,0,12,8,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step415669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415670⟩, True.intro⟩, step415671⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293788 : Forces 13 101 13 [1,3,0,10,0,12,8,5,6,0,7,2] [] Required := by
  refine advance 6 8 ?_ step372176
  decide +kernel

theorem step293789 : Forces 13 101 13 [1,3,0,10,0,0,8,5,6,12,7,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step203005 : Forces 13 101 12 [1,3,0,10,0,0,8,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step293785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293786⟩, True.intro⟩, step293787⟩, step293788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128549 : Forces 13 101 11 [1,3,0,10,0,0,8,5,6,0,7,2] [] Required := by
  refine advance 7 9 ?_ step203005
  decide +kernel

theorem step128550 : Forces 13 101 11 [1,3,0,0,10,0,8,5,6,0,7,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628d2c518828c2),(2,p 0x18c61218c6)] ?_
  decide +kernel

theorem step128551 : Forces 13 101 11 [1,3,0,0,0,10,8,5,6,0,7,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520528e44d24418820c2),(1667,p 0x52942c91c318818c2),(3333,p 0x162108)] ?_
  decide +kernel

theorem step128552 : Forces 13 101 11 [1,3,0,0,0,0,8,5,6,10,7,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step70808 : Forces 13 101 10 [1,3,0,0,0,0,8,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step128547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128548⟩, step128549⟩, step128550⟩, step128551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33012 : Forces 13 101 9 [1,3,0,0,0,0,8,5,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70808
  decide +kernel

theorem step33013 : Forces 13 101 9 [1,3,0,0,0,0,0,5,6,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step14618 : Forces 13 101 8 [1,3,0,0,0,0,0,5,6,0,7,2] [] Required := by
  refine splitGap ?_ step33007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33008⟩, step33009⟩, step33010⟩, step33011⟩, step33012⟩, True.intro⟩, True.intro⟩, step33013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14619 : Forces 13 101 8 [1,3,0,0,0,0,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101

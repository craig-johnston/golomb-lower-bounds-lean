import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step153015 : Forces 13 101 11 [1,6,9,0,0,0,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a278a41852082902),(1,p 0x1931492689e68841842082102),(1,p 0x314a2279a2908)] ?_
  decide +kernel

theorem step234171 : Forces 13 101 12 [1,6,9,10,0,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step234172 : Forces 13 101 12 [1,6,9,10,11,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step394733 : Forces 13 101 14 [1,6,9,10,0,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428477 : Forces 13 101 15 [1,6,9,10,13,11,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428478 : Forces 13 101 15 [1,6,9,10,13,11,14,8,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step428479 : Forces 13 101 15 [1,6,9,10,13,11,0,8,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394734 : Forces 13 101 14 [1,6,9,10,13,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428478⟩, True.intro⟩, True.intro⟩, step428479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394735 : Forces 13 101 14 [1,6,9,10,0,11,13,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step394736 : Forces 13 101 14 [1,6,9,10,0,11,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329486 : Forces 13 101 13 [1,6,9,10,0,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394734⟩, True.intro⟩, step394735⟩, True.intro⟩, True.intro⟩, step394736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234173 : Forces 13 101 12 [1,6,9,10,0,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329486
  decide +kernel

theorem step234174 : Forces 13 101 12 [1,6,9,10,0,0,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step234175 : Forces 13 101 12 [1,6,9,10,0,0,0,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153016 : Forces 13 101 11 [1,6,9,10,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234172⟩, step234173⟩, step234174⟩, True.intro⟩, True.intro⟩, step234175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234176 : Forces 13 101 12 [1,6,9,0,10,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step234177 : Forces 13 101 12 [1,6,9,11,10,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step394737 : Forces 13 101 14 [1,6,9,0,10,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428480 : Forces 13 101 15 [1,6,9,13,10,11,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428481 : Forces 13 101 15 [1,6,9,13,10,11,14,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step428482 : Forces 13 101 15 [1,6,9,13,10,11,0,8,4,14,3,2] [] Required := by
  refine collision 3 5 8 12 23 ?_
  decide +kernel

theorem step394738 : Forces 13 101 14 [1,6,9,13,10,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428481⟩, True.intro⟩, True.intro⟩, step428482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394739 : Forces 13 101 14 [1,6,9,0,10,11,13,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step394740 : Forces 13 101 14 [1,6,9,0,10,11,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329487 : Forces 13 101 13 [1,6,9,0,10,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394738⟩, True.intro⟩, True.intro⟩, step394739⟩, True.intro⟩, True.intro⟩, step394740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234178 : Forces 13 101 12 [1,6,9,0,10,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329487
  decide +kernel

theorem step394741 : Forces 13 101 14 [1,6,9,0,10,0,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394742 : Forces 13 101 14 [1,6,9,13,10,0,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step394743 : Forces 13 101 14 [1,6,9,0,10,13,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394744 : Forces 13 101 14 [1,6,9,0,10,0,11,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329488 : Forces 13 101 13 [1,6,9,0,10,0,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394742⟩, True.intro⟩, step394743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234179 : Forces 13 101 12 [1,6,9,0,10,0,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329488
  decide +kernel

theorem step234180 : Forces 13 101 12 [1,6,9,0,10,0,0,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153017 : Forces 13 101 11 [1,6,9,0,10,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234177⟩, True.intro⟩, step234178⟩, step234179⟩, True.intro⟩, True.intro⟩, step234180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234181 : Forces 13 101 12 [1,6,9,0,0,10,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step394745 : Forces 13 101 14 [1,6,9,11,0,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428483 : Forces 13 101 15 [1,6,9,11,13,10,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428484 : Forces 13 101 15 [1,6,9,11,13,10,14,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step428485 : Forces 13 101 15 [1,6,9,11,13,10,0,8,4,14,3,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step394746 : Forces 13 101 14 [1,6,9,11,13,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428484⟩, True.intro⟩, True.intro⟩, step428485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428486 : Forces 13 101 15 [1,6,9,11,0,10,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428487 : Forces 13 101 15 [1,6,9,11,14,10,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step428488 : Forces 13 101 15 [1,6,9,11,0,10,13,8,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394747 : Forces 13 101 14 [1,6,9,11,0,10,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394748 : Forces 13 101 14 [1,6,9,11,0,10,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329489 : Forces 13 101 13 [1,6,9,11,0,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394746⟩, True.intro⟩, step394747⟩, True.intro⟩, True.intro⟩, step394748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234182 : Forces 13 101 12 [1,6,9,11,0,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329489
  decide +kernel

theorem step394749 : Forces 13 101 14 [1,6,9,0,11,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428489 : Forces 13 101 15 [1,6,9,13,11,10,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428490 : Forces 13 101 15 [1,6,9,13,11,10,14,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step428491 : Forces 13 101 15 [1,6,9,13,11,10,0,8,4,14,3,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step394750 : Forces 13 101 14 [1,6,9,13,11,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428490⟩, True.intro⟩, True.intro⟩, step428491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394751 : Forces 13 101 14 [1,6,9,0,11,10,13,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step394752 : Forces 13 101 14 [1,6,9,0,11,10,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329490 : Forces 13 101 13 [1,6,9,0,11,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394750⟩, True.intro⟩, True.intro⟩, step394751⟩, True.intro⟩, True.intro⟩, step394752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234183 : Forces 13 101 12 [1,6,9,0,11,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329490
  decide +kernel

theorem step394753 : Forces 13 101 14 [1,6,9,0,0,10,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394754 : Forces 13 101 14 [1,6,9,13,0,10,11,8,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step394755 : Forces 13 101 14 [1,6,9,0,13,10,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394756 : Forces 13 101 14 [1,6,9,0,0,10,11,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step329491 : Forces 13 101 13 [1,6,9,0,0,10,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394754⟩, step394755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234184 : Forces 13 101 12 [1,6,9,0,0,10,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329491
  decide +kernel

theorem step234185 : Forces 13 101 12 [1,6,9,0,0,10,0,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153018 : Forces 13 101 11 [1,6,9,0,0,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234182⟩, step234183⟩, True.intro⟩, step234184⟩, True.intro⟩, True.intro⟩, step234185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234186 : Forces 13 101 12 [1,6,9,0,0,0,10,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a278a41852082902),(1,p 0x64c52489e68841842082102),(1,p 0xc52879a2908)] ?_
  decide +kernel

theorem step394757 : Forces 13 101 14 [1,6,9,11,0,0,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step428492 : Forces 13 101 15 [1,6,9,11,13,0,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step428493 : Forces 13 101 15 [1,6,9,11,13,14,10,8,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 24 ?_
  decide +kernel

theorem step428494 : Forces 13 101 15 [1,6,9,11,13,0,10,8,4,14,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step394758 : Forces 13 101 14 [1,6,9,11,13,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428495 : Forces 13 101 15 [1,6,9,11,0,13,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428496 : Forces 13 101 15 [1,6,9,11,14,13,10,8,4,0,3,2] [] Required := by
  refine collision 0 4 4 6 27 ?_
  decide +kernel

theorem step428497 : Forces 13 101 15 [1,6,9,11,0,13,10,8,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394759 : Forces 13 101 14 [1,6,9,11,0,13,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394760 : Forces 13 101 14 [1,6,9,11,0,0,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329492 : Forces 13 101 13 [1,6,9,11,0,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394758⟩, step394759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234187 : Forces 13 101 12 [1,6,9,11,0,0,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329492
  decide +kernel

theorem step394761 : Forces 13 101 14 [1,6,9,0,11,0,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394762 : Forces 13 101 14 [1,6,9,13,11,0,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step428498 : Forces 13 101 15 [1,6,9,0,11,13,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428499 : Forces 13 101 15 [1,6,9,14,11,13,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step428500 : Forces 13 101 15 [1,6,9,0,11,13,10,8,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394763 : Forces 13 101 14 [1,6,9,0,11,13,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394764 : Forces 13 101 14 [1,6,9,0,11,0,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329493 : Forces 13 101 13 [1,6,9,0,11,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394762⟩, True.intro⟩, step394763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234188 : Forces 13 101 12 [1,6,9,0,11,0,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329493
  decide +kernel

theorem step394765 : Forces 13 101 14 [1,6,9,0,0,11,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step394766 : Forces 13 101 14 [1,6,9,13,0,11,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step428501 : Forces 13 101 15 [1,6,9,0,13,11,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428502 : Forces 13 101 15 [1,6,9,14,13,11,10,8,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step428503 : Forces 13 101 15 [1,6,9,0,13,11,10,8,4,14,3,2] [] Required := by
  refine collision 5 7 8 11 21 ?_
  decide +kernel

theorem step394767 : Forces 13 101 14 [1,6,9,0,13,11,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394768 : Forces 13 101 14 [1,6,9,0,0,11,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329494 : Forces 13 101 13 [1,6,9,0,0,11,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394766⟩, step394767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394768⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234189 : Forces 13 101 12 [1,6,9,0,0,11,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329494
  decide +kernel

theorem step234190 : Forces 13 101 12 [1,6,9,0,0,0,10,8,4,11,3,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step153019 : Forces 13 101 11 [1,6,9,0,0,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234187⟩, step234188⟩, step234189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153020 : Forces 13 101 11 [1,6,9,0,0,0,0,8,4,10,3,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step89990 : Forces 13 101 10 [1,6,9,0,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153016⟩, step153017⟩, step153018⟩, step153019⟩, True.intro⟩, True.intro⟩, step153020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153021 : Forces 13 101 11 [1,6,0,9,0,0,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step234191 : Forces 13 101 12 [1,6,10,9,0,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step234192 : Forces 13 101 12 [1,6,10,9,11,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step394769 : Forces 13 101 14 [1,6,10,9,0,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428504 : Forces 13 101 15 [1,6,10,9,13,11,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428505 : Forces 13 101 15 [1,6,10,9,13,11,14,8,4,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step428506 : Forces 13 101 15 [1,6,10,9,13,11,0,8,4,14,3,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step394770 : Forces 13 101 14 [1,6,10,9,13,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428505⟩, True.intro⟩, True.intro⟩, step428506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394771 : Forces 13 101 14 [1,6,10,9,0,11,13,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step394772 : Forces 13 101 14 [1,6,10,9,0,11,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329495 : Forces 13 101 13 [1,6,10,9,0,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394770⟩, True.intro⟩, step394771⟩, True.intro⟩, True.intro⟩, step394772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234193 : Forces 13 101 12 [1,6,10,9,0,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329495
  decide +kernel

theorem step234194 : Forces 13 101 12 [1,6,10,9,0,0,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step234195 : Forces 13 101 12 [1,6,10,9,0,0,0,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153022 : Forces 13 101 11 [1,6,10,9,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234192⟩, step234193⟩, step234194⟩, True.intro⟩, True.intro⟩, step234195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234196 : Forces 13 101 12 [1,6,0,9,10,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step234197 : Forces 13 101 12 [1,6,11,9,10,0,0,8,4,0,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x19314918a4134c73143188),(2222,p 0x1e318c)] ?_
  decide +kernel

theorem step394773 : Forces 13 101 14 [1,6,0,9,10,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394774 : Forces 13 101 14 [1,6,13,9,10,11,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step394775 : Forces 13 101 14 [1,6,0,9,10,11,13,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step394776 : Forces 13 101 14 [1,6,0,9,10,11,0,8,4,13,3,2] [] Required := by
  refine collision 3 6 7 12 30 ?_
  decide +kernel

theorem step329496 : Forces 13 101 13 [1,6,0,9,10,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394775⟩, True.intro⟩, True.intro⟩, step394776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234198 : Forces 13 101 12 [1,6,0,9,10,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329496
  decide +kernel

theorem step234199 : Forces 13 101 12 [1,6,0,9,10,0,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step234200 : Forces 13 101 12 [1,6,0,9,10,0,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step153023 : Forces 13 101 11 [1,6,0,9,10,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234197⟩, True.intro⟩, True.intro⟩, step234198⟩, step234199⟩, True.intro⟩, True.intro⟩, step234200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234201 : Forces 13 101 12 [1,6,0,9,0,10,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step394777 : Forces 13 101 14 [1,6,11,9,0,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step428507 : Forces 13 101 15 [1,6,11,9,13,10,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428508 : Forces 13 101 15 [1,6,11,9,13,10,14,8,4,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step428509 : Forces 13 101 15 [1,6,11,9,13,10,0,8,4,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step394778 : Forces 13 101 14 [1,6,11,9,13,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428508⟩, True.intro⟩, True.intro⟩, step428509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428510 : Forces 13 101 15 [1,6,11,9,0,10,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step428511 : Forces 13 101 15 [1,6,11,9,14,10,13,8,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step428512 : Forces 13 101 15 [1,6,11,9,0,10,13,8,4,14,3,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step394779 : Forces 13 101 14 [1,6,11,9,0,10,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428512⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394780 : Forces 13 101 14 [1,6,11,9,0,10,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329497 : Forces 13 101 13 [1,6,11,9,0,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394778⟩, True.intro⟩, step394779⟩, True.intro⟩, True.intro⟩, step394780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234202 : Forces 13 101 12 [1,6,11,9,0,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329497
  decide +kernel

theorem step394781 : Forces 13 101 14 [1,6,0,9,11,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394782 : Forces 13 101 14 [1,6,13,9,11,10,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394783 : Forces 13 101 14 [1,6,0,9,11,10,13,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step394784 : Forces 13 101 14 [1,6,0,9,11,10,0,8,4,13,3,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step329498 : Forces 13 101 13 [1,6,0,9,11,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394783⟩, True.intro⟩, True.intro⟩, step394784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234203 : Forces 13 101 12 [1,6,0,9,11,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329498
  decide +kernel

theorem step394785 : Forces 13 101 14 [1,6,0,9,0,10,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394786 : Forces 13 101 14 [1,6,13,9,0,10,11,8,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step394787 : Forces 13 101 14 [1,6,0,9,13,10,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step394788 : Forces 13 101 14 [1,6,0,9,0,10,11,8,4,13,3,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step329499 : Forces 13 101 13 [1,6,0,9,0,10,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394786⟩, True.intro⟩, step394787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234204 : Forces 13 101 12 [1,6,0,9,0,10,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329499
  decide +kernel

theorem step234205 : Forces 13 101 12 [1,6,0,9,0,10,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step153024 : Forces 13 101 11 [1,6,0,9,0,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234202⟩, True.intro⟩, step234203⟩, True.intro⟩, step234204⟩, True.intro⟩, True.intro⟩, step234205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234206 : Forces 13 101 12 [1,6,0,9,0,0,10,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step234207 : Forces 13 101 12 [1,6,11,9,0,0,10,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step394789 : Forces 13 101 14 [1,6,0,9,11,0,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394790 : Forces 13 101 14 [1,6,13,9,11,0,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step428513 : Forces 13 101 15 [1,6,0,9,11,13,10,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428514 : Forces 13 101 15 [1,6,14,9,11,13,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step428515 : Forces 13 101 15 [1,6,0,9,11,13,10,8,4,14,3,2] [] Required := by
  refine collision 5 7 8 12 23 ?_
  decide +kernel

theorem step394791 : Forces 13 101 14 [1,6,0,9,11,13,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394792 : Forces 13 101 14 [1,6,0,9,11,0,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329500 : Forces 13 101 13 [1,6,0,9,11,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394790⟩, True.intro⟩, True.intro⟩, step394791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234208 : Forces 13 101 12 [1,6,0,9,11,0,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329500
  decide +kernel

theorem step394793 : Forces 13 101 14 [1,6,0,9,0,11,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step394794 : Forces 13 101 14 [1,6,13,9,0,11,10,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step394795 : Forces 13 101 14 [1,6,0,9,13,11,10,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394796 : Forces 13 101 14 [1,6,0,9,0,11,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329501 : Forces 13 101 13 [1,6,0,9,0,11,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394794⟩, True.intro⟩, step394795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234209 : Forces 13 101 12 [1,6,0,9,0,11,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329501
  decide +kernel

theorem step234210 : Forces 13 101 12 [1,6,0,9,0,0,10,8,4,11,3,2] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step153025 : Forces 13 101 11 [1,6,0,9,0,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234207⟩, True.intro⟩, step234208⟩, step234209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234210⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153026 : Forces 13 101 11 [1,6,0,9,0,0,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step89991 : Forces 13 101 10 [1,6,0,9,0,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153022⟩, True.intro⟩, step153023⟩, step153024⟩, step153025⟩, True.intro⟩, True.intro⟩, step153026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153027 : Forces 13 101 11 [1,6,0,0,9,0,0,8,4,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step234211 : Forces 13 101 12 [1,6,10,0,9,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step394797 : Forces 13 101 14 [1,6,10,11,9,0,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step428516 : Forces 13 101 15 [1,6,10,11,9,13,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428517 : Forces 13 101 15 [1,6,10,11,9,13,14,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step428518 : Forces 13 101 15 [1,6,10,11,9,13,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394798 : Forces 13 101 14 [1,6,10,11,9,13,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428517⟩, True.intro⟩, True.intro⟩, step428518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394799 : Forces 13 101 14 [1,6,10,11,9,0,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394800 : Forces 13 101 14 [1,6,10,11,9,0,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329502 : Forces 13 101 13 [1,6,10,11,9,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394798⟩, step394799⟩, True.intro⟩, True.intro⟩, step394800⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234212 : Forces 13 101 12 [1,6,10,11,9,0,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329502
  decide +kernel

theorem step394801 : Forces 13 101 14 [1,6,10,0,9,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428519 : Forces 13 101 15 [1,6,10,13,9,11,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428520 : Forces 13 101 15 [1,6,10,13,9,11,14,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step428521 : Forces 13 101 15 [1,6,10,13,9,11,0,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394802 : Forces 13 101 14 [1,6,10,13,9,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428520⟩, True.intro⟩, True.intro⟩, step428521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428522 : Forces 13 101 15 [1,6,10,0,9,11,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428523 : Forces 13 101 15 [1,6,10,14,9,11,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step428524 : Forces 13 101 15 [1,6,10,0,9,11,13,8,4,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step394803 : Forces 13 101 14 [1,6,10,0,9,11,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394804 : Forces 13 101 14 [1,6,10,0,9,11,0,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329503 : Forces 13 101 13 [1,6,10,0,9,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394802⟩, True.intro⟩, True.intro⟩, step394803⟩, True.intro⟩, True.intro⟩, step394804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234213 : Forces 13 101 12 [1,6,10,0,9,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329503
  decide +kernel

theorem step394805 : Forces 13 101 14 [1,6,10,0,9,0,11,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step394806 : Forces 13 101 14 [1,6,10,13,9,0,11,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step428525 : Forces 13 101 15 [1,6,10,0,9,13,11,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428526 : Forces 13 101 15 [1,6,10,14,9,13,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step428527 : Forces 13 101 15 [1,6,10,0,9,13,11,8,4,14,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step394807 : Forces 13 101 14 [1,6,10,0,9,13,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394808 : Forces 13 101 14 [1,6,10,0,9,0,11,8,4,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step329504 : Forces 13 101 13 [1,6,10,0,9,0,11,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394806⟩, True.intro⟩, step394807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234214 : Forces 13 101 12 [1,6,10,0,9,0,11,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329504
  decide +kernel

theorem step234215 : Forces 13 101 12 [1,6,10,0,9,0,0,8,4,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step153028 : Forces 13 101 11 [1,6,10,0,9,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step234212⟩, True.intro⟩, step234213⟩, step234214⟩, True.intro⟩, True.intro⟩, step234215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234216 : Forces 13 101 12 [1,6,0,10,9,0,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step394809 : Forces 13 101 14 [1,6,11,10,9,0,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step428528 : Forces 13 101 15 [1,6,11,10,9,13,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428529 : Forces 13 101 15 [1,6,11,10,9,13,14,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step428530 : Forces 13 101 15 [1,6,11,10,9,13,0,8,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394810 : Forces 13 101 14 [1,6,11,10,9,13,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428529⟩, True.intro⟩, True.intro⟩, step428530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394811 : Forces 13 101 14 [1,6,11,10,9,0,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step394812 : Forces 13 101 14 [1,6,11,10,9,0,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329505 : Forces 13 101 13 [1,6,11,10,9,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394810⟩, step394811⟩, True.intro⟩, True.intro⟩, step394812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234217 : Forces 13 101 12 [1,6,11,10,9,0,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329505
  decide +kernel

theorem step394813 : Forces 13 101 14 [1,6,0,10,9,11,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394814 : Forces 13 101 14 [1,6,13,10,9,11,0,8,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step428531 : Forces 13 101 15 [1,6,0,10,9,11,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428532 : Forces 13 101 15 [1,6,14,10,9,11,13,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step428533 : Forces 13 101 15 [1,6,0,10,9,11,13,8,4,14,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step394815 : Forces 13 101 14 [1,6,0,10,9,11,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394816 : Forces 13 101 14 [1,6,0,10,9,11,0,8,4,13,3,2] [] Required := by
  refine collision 4 6 8 11 20 ?_
  decide +kernel

theorem step329506 : Forces 13 101 13 [1,6,0,10,9,11,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394815⟩, True.intro⟩, True.intro⟩, step394816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234218 : Forces 13 101 12 [1,6,0,10,9,11,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329506
  decide +kernel

theorem step234219 : Forces 13 101 12 [1,6,0,10,9,0,11,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step234220 : Forces 13 101 12 [1,6,0,10,9,0,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step153029 : Forces 13 101 11 [1,6,0,10,9,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234217⟩, True.intro⟩, True.intro⟩, step234218⟩, step234219⟩, True.intro⟩, True.intro⟩, step234220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234221 : Forces 13 101 12 [1,6,0,0,9,10,0,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step394817 : Forces 13 101 14 [1,6,11,0,9,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step428534 : Forces 13 101 15 [1,6,11,13,9,10,0,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step428535 : Forces 13 101 15 [1,6,11,13,9,10,14,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step428536 : Forces 13 101 15 [1,6,11,13,9,10,0,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394818 : Forces 13 101 14 [1,6,11,13,9,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428535⟩, True.intro⟩, True.intro⟩, step428536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428537 : Forces 13 101 15 [1,6,11,0,9,10,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428538 : Forces 13 101 15 [1,6,11,14,9,10,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428539 : Forces 13 101 15 [1,6,11,0,9,10,13,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394819 : Forces 13 101 14 [1,6,11,0,9,10,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394820 : Forces 13 101 14 [1,6,11,0,9,10,0,8,4,13,3,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step329507 : Forces 13 101 13 [1,6,11,0,9,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step394818⟩, True.intro⟩, True.intro⟩, step394819⟩, True.intro⟩, True.intro⟩, step394820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234222 : Forces 13 101 12 [1,6,11,0,9,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329507
  decide +kernel

theorem step394821 : Forces 13 101 14 [1,6,0,11,9,10,0,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step394822 : Forces 13 101 14 [1,6,13,11,9,10,0,8,4,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step428540 : Forces 13 101 15 [1,6,0,11,9,10,13,8,4,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step428541 : Forces 13 101 15 [1,6,14,11,9,10,13,8,4,0,3,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step428542 : Forces 13 101 15 [1,6,0,11,9,10,13,8,4,14,3,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step394823 : Forces 13 101 14 [1,6,0,11,9,10,13,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step428540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step394824 : Forces 13 101 14 [1,6,0,11,9,10,0,8,4,13,3,2] [] Required := by
  refine collision 3 5 8 11 20 ?_
  decide +kernel

theorem step329508 : Forces 13 101 13 [1,6,0,11,9,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394823⟩, True.intro⟩, True.intro⟩, step394824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234223 : Forces 13 101 12 [1,6,0,11,9,10,0,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329508
  decide +kernel

theorem step234224 : Forces 13 101 12 [1,6,0,0,9,10,11,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step234225 : Forces 13 101 12 [1,6,0,0,9,10,0,8,4,11,3,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step153030 : Forces 13 101 11 [1,6,0,0,9,10,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234222⟩, step234223⟩, True.intro⟩, True.intro⟩, step234224⟩, True.intro⟩, True.intro⟩, step234225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234226 : Forces 13 101 12 [1,6,0,0,9,0,10,8,4,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step234227 : Forces 13 101 12 [1,6,11,0,9,0,10,8,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step394825 : Forces 13 101 14 [1,6,0,11,9,0,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step394826 : Forces 13 101 14 [1,6,13,11,9,0,10,8,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step394827 : Forces 13 101 14 [1,6,0,11,9,13,10,8,4,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step394828 : Forces 13 101 14 [1,6,0,11,9,0,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329509 : Forces 13 101 13 [1,6,0,11,9,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394826⟩, True.intro⟩, True.intro⟩, step394827⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234228 : Forces 13 101 12 [1,6,0,11,9,0,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329509
  decide +kernel

theorem step394829 : Forces 13 101 14 [1,6,0,0,9,11,10,8,4,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step394830 : Forces 13 101 14 [1,6,13,0,9,11,10,8,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step394831 : Forces 13 101 14 [1,6,0,13,9,11,10,8,4,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step394832 : Forces 13 101 14 [1,6,0,0,9,11,10,8,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step329510 : Forces 13 101 13 [1,6,0,0,9,11,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step394829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step394830⟩, step394831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step394832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step234229 : Forces 13 101 12 [1,6,0,0,9,11,10,8,4,0,3,2] [] Required := by
  refine advance 7 9 ?_ step329510
  decide +kernel

theorem step234230 : Forces 13 101 12 [1,6,0,0,9,0,10,8,4,11,3,2] [] Required := by
  refine collision 6 8 8 11 18 ?_
  decide +kernel

theorem step153031 : Forces 13 101 11 [1,6,0,0,9,0,10,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step234226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step234227⟩, step234228⟩, True.intro⟩, step234229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step234230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153032 : Forces 13 101 11 [1,6,0,0,9,0,0,8,4,10,3,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step89992 : Forces 13 101 10 [1,6,0,0,9,0,0,8,4,0,3,2] [] Required := by
  refine splitGap ?_ step153027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153028⟩, step153029⟩, True.intro⟩, step153030⟩, step153031⟩, True.intro⟩, True.intro⟩, step153032⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

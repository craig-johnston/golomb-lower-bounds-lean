import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35178 : Forces 13 101 9 [1,5,0,3,0,0,0,0,4,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step35179 : Forces 13 101 9 [1,5,8,3,0,0,0,0,4,0,7,2] [] Required := by
  refine priced 3 [(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step134797 : Forces 13 101 11 [1,5,0,3,8,0,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step134798 : Forces 13 101 11 [1,5,10,3,8,0,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step303704 : Forces 13 101 13 [1,5,0,3,8,10,0,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step303705 : Forces 13 101 13 [1,5,12,3,8,10,0,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step377208 : Forces 13 101 14 [1,5,0,3,8,10,12,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377209 : Forces 13 101 14 [1,5,13,3,8,10,12,0,4,0,7,2] [] Required := by
  refine collision 0 4 5 7 22 ?_
  decide +kernel

theorem step377210 : Forces 13 101 14 [1,5,0,3,8,10,12,13,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step377211 : Forces 13 101 14 [1,5,0,3,8,10,12,0,4,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step303706 : Forces 13 101 13 [1,5,0,3,8,10,12,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step377208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377210⟩, True.intro⟩, step377211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303707 : Forces 13 101 13 [1,5,0,3,8,10,0,12,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step303708 : Forces 13 101 13 [1,5,0,3,8,10,0,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step211143 : Forces 13 101 12 [1,5,0,3,8,10,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303706⟩, step303707⟩, True.intro⟩, step303708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134799 : Forces 13 101 11 [1,5,0,3,8,10,0,0,4,0,7,2] [] Required := by
  refine advance 3 5 ?_ step211143
  decide +kernel

theorem step303709 : Forces 13 101 13 [1,5,0,3,8,0,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step303710 : Forces 13 101 13 [1,5,12,3,8,0,10,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step377212 : Forces 13 101 14 [1,5,0,3,8,12,10,0,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377213 : Forces 13 101 14 [1,5,13,3,8,12,10,0,4,0,7,2] [] Required := by
  refine collision 0 4 5 7 22 ?_
  decide +kernel

theorem step377214 : Forces 13 101 14 [1,5,0,3,8,12,10,13,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step377215 : Forces 13 101 14 [1,5,0,3,8,12,10,0,4,13,7,2] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step303711 : Forces 13 101 13 [1,5,0,3,8,12,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step377212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377214⟩, True.intro⟩, step377215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303712 : Forces 13 101 13 [1,5,0,3,8,0,10,12,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c8314398834518828c2)] ?_
  decide +kernel

theorem step303713 : Forces 13 101 13 [1,5,0,3,8,0,10,0,4,12,7,2] [] Required := by
  refine priced 10000 [(889,p 0x32520e4c731439882c518828c2),(222,p 0x2a4a0e3c731439882c518828c2)] ?_
  decide +kernel

theorem step211144 : Forces 13 101 12 [1,5,0,3,8,0,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303710⟩, True.intro⟩, True.intro⟩, step303711⟩, True.intro⟩, step303712⟩, True.intro⟩, step303713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134800 : Forces 13 101 11 [1,5,0,3,8,0,10,0,4,0,7,2] [] Required := by
  refine advance 3 5 ?_ step211144
  decide +kernel

theorem step134801 : Forces 13 101 11 [1,5,0,3,8,0,0,10,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step134802 : Forces 13 101 11 [1,5,0,3,8,0,0,0,4,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x65344731439882c518828c2),(1,p 0x89e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step74972 : Forces 13 101 10 [1,5,0,3,8,0,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step134797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134798⟩, True.intro⟩, True.intro⟩, step134799⟩, step134800⟩, step134801⟩, True.intro⟩, step134802⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35180 : Forces 13 101 9 [1,5,0,3,8,0,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74972
  decide +kernel

theorem step134803 : Forces 13 101 11 [1,5,0,3,0,8,0,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134804 : Forces 13 101 11 [1,5,10,3,0,8,0,0,4,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x64b5249a641cc3462902946)] ?_
  decide +kernel

theorem step211145 : Forces 13 101 12 [1,5,0,3,10,8,0,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step211146 : Forces 13 101 12 [1,5,11,3,10,8,0,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step303714 : Forces 13 101 13 [1,5,0,3,10,8,11,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303715 : Forces 13 101 13 [1,5,12,3,10,8,11,0,4,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step303716 : Forces 13 101 13 [1,5,0,3,10,8,11,12,4,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step303717 : Forces 13 101 13 [1,5,0,3,10,8,11,0,4,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step211147 : Forces 13 101 12 [1,5,0,3,10,8,11,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303716⟩, True.intro⟩, step303717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211148 : Forces 13 101 12 [1,5,0,3,10,8,0,11,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step211149 : Forces 13 101 12 [1,5,0,3,10,8,0,0,4,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step134805 : Forces 13 101 11 [1,5,0,3,10,8,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step211145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211147⟩, step211148⟩, True.intro⟩, step211149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211150 : Forces 13 101 12 [1,5,0,3,0,8,10,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211151 : Forces 13 101 12 [1,5,11,3,0,8,10,0,4,0,7,2] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x3262924c941c420c3462902946)] ?_
  decide +kernel

theorem step303718 : Forces 13 101 13 [1,5,0,3,11,8,10,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303719 : Forces 13 101 13 [1,5,12,3,11,8,10,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step303720 : Forces 13 101 13 [1,5,0,3,11,8,10,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step303721 : Forces 13 101 13 [1,5,0,3,11,8,10,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step211152 : Forces 13 101 12 [1,5,0,3,11,8,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303720⟩, True.intro⟩, step303721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303722 : Forces 13 101 13 [1,5,0,3,0,8,10,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303723 : Forces 13 101 13 [1,5,12,3,0,8,10,11,4,0,7,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303724 : Forces 13 101 13 [1,5,0,3,12,8,10,11,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303725 : Forces 13 101 13 [1,5,0,3,0,8,10,11,4,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step211153 : Forces 13 101 12 [1,5,0,3,0,8,10,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step303722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303723⟩, True.intro⟩, step303724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211154 : Forces 13 101 12 [1,5,0,3,0,8,10,0,4,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134806 : Forces 13 101 11 [1,5,0,3,0,8,10,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step211150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211151⟩, True.intro⟩, step211152⟩, True.intro⟩, True.intro⟩, step211153⟩, True.intro⟩, step211154⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211155 : Forces 13 101 12 [1,5,0,3,0,8,0,10,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211156 : Forces 13 101 12 [1,5,11,3,0,8,0,10,4,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211157 : Forces 13 101 12 [1,5,0,3,11,8,0,10,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step303726 : Forces 13 101 13 [1,5,0,3,0,8,11,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303727 : Forces 13 101 13 [1,5,12,3,0,8,11,10,4,0,7,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step303728 : Forces 13 101 13 [1,5,0,3,12,8,11,10,4,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step303729 : Forces 13 101 13 [1,5,0,3,0,8,11,10,4,12,7,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step211158 : Forces 13 101 12 [1,5,0,3,0,8,11,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step303726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303727⟩, True.intro⟩, step303728⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211159 : Forces 13 101 12 [1,5,0,3,0,8,0,10,4,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step134807 : Forces 13 101 11 [1,5,0,3,0,8,0,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step211155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211156⟩, True.intro⟩, step211157⟩, True.intro⟩, step211158⟩, True.intro⟩, True.intro⟩, step211159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211160 : Forces 13 101 12 [1,5,0,3,0,8,0,0,4,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211161 : Forces 13 101 12 [1,5,11,3,0,8,0,0,4,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step211162 : Forces 13 101 12 [1,5,0,3,11,8,0,0,4,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step211163 : Forces 13 101 12 [1,5,0,3,0,8,11,0,4,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step211164 : Forces 13 101 12 [1,5,0,3,0,8,0,11,4,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step134808 : Forces 13 101 11 [1,5,0,3,0,8,0,0,4,10,7,2] [] Required := by
  refine splitGap ?_ step211160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211161⟩, True.intro⟩, step211162⟩, True.intro⟩, step211163⟩, step211164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74973 : Forces 13 101 10 [1,5,0,3,0,8,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step134803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134804⟩, True.intro⟩, step134805⟩, True.intro⟩, step134806⟩, step134807⟩, True.intro⟩, step134808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35181 : Forces 13 101 9 [1,5,0,3,0,8,0,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74973
  decide +kernel

theorem step134809 : Forces 13 101 11 [1,5,0,3,0,0,8,0,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step134810 : Forces 13 101 11 [1,5,10,3,0,0,8,0,4,0,7,2] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913462902946)] ?_
  decide +kernel

theorem step211165 : Forces 13 101 12 [1,5,0,3,10,0,8,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step211166 : Forces 13 101 12 [1,5,11,3,10,0,8,0,4,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step303730 : Forces 13 101 13 [1,5,0,3,10,11,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303731 : Forces 13 101 13 [1,5,12,3,10,11,8,0,4,0,7,2] [] Required := by
  refine collision 0 4 4 6 21 ?_
  decide +kernel

theorem step303732 : Forces 13 101 13 [1,5,0,3,10,11,8,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step303733 : Forces 13 101 13 [1,5,0,3,10,11,8,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step211167 : Forces 13 101 12 [1,5,0,3,10,11,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303732⟩, True.intro⟩, step303733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211168 : Forces 13 101 12 [1,5,0,3,10,0,8,11,4,0,7,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e4c731439882c518828c2),(2,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step211169 : Forces 13 101 12 [1,5,0,3,10,0,8,0,4,11,7,2] [] Required := by
  refine priced 25 [(2,p 0x32520e4c731439882c518828c2),(1,p 0x2a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step134811 : Forces 13 101 11 [1,5,0,3,10,0,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step211165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211166⟩, True.intro⟩, True.intro⟩, step211167⟩, True.intro⟩, step211168⟩, True.intro⟩, step211169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211170 : Forces 13 101 12 [1,5,0,3,0,10,8,0,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step211171 : Forces 13 101 12 [1,5,11,3,0,10,8,0,4,0,7,2] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830f1ca40c51852882942),(3,p 0x3262924c941c420c3462902946)] ?_
  decide +kernel

theorem step303734 : Forces 13 101 13 [1,5,0,3,11,10,8,0,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step303735 : Forces 13 101 13 [1,5,12,3,11,10,8,0,4,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step303736 : Forces 13 101 13 [1,5,0,3,11,10,8,12,4,0,7,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step303737 : Forces 13 101 13 [1,5,0,3,11,10,8,0,4,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step211172 : Forces 13 101 12 [1,5,0,3,11,10,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step303734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303736⟩, True.intro⟩, step303737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303738 : Forces 13 101 13 [1,5,0,3,0,10,8,11,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303739 : Forces 13 101 13 [1,5,12,3,0,10,8,11,4,0,7,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303740 : Forces 13 101 13 [1,5,0,3,12,10,8,11,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303741 : Forces 13 101 13 [1,5,0,3,0,10,8,11,4,12,7,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step211173 : Forces 13 101 12 [1,5,0,3,0,10,8,11,4,0,7,2] [] Required := by
  refine splitGap ?_ step303738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303739⟩, True.intro⟩, step303740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211174 : Forces 13 101 12 [1,5,0,3,0,10,8,0,4,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134812 : Forces 13 101 11 [1,5,0,3,0,10,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step211170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211171⟩, True.intro⟩, step211172⟩, True.intro⟩, True.intro⟩, step211173⟩, True.intro⟩, step211174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211175 : Forces 13 101 12 [1,5,0,3,0,0,8,10,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211176 : Forces 13 101 12 [1,5,11,3,0,0,8,10,4,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step211177 : Forces 13 101 12 [1,5,0,3,11,0,8,10,4,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step303742 : Forces 13 101 13 [1,5,0,3,0,11,8,10,4,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303743 : Forces 13 101 13 [1,5,12,3,0,11,8,10,4,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step303744 : Forces 13 101 13 [1,5,0,3,12,11,8,10,4,0,7,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step303745 : Forces 13 101 13 [1,5,0,3,0,11,8,10,4,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step211178 : Forces 13 101 12 [1,5,0,3,0,11,8,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step303742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303743⟩, True.intro⟩, step303744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211179 : Forces 13 101 12 [1,5,0,3,0,0,8,10,4,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134813 : Forces 13 101 11 [1,5,0,3,0,0,8,10,4,0,7,2] [] Required := by
  refine splitGap ?_ step211175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211176⟩, True.intro⟩, step211177⟩, step211178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134814 : Forces 13 101 11 [1,5,0,3,0,0,8,0,4,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x64a41c99e39482c518828c2),(1,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step74974 : Forces 13 101 10 [1,5,0,3,0,0,8,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step134809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134810⟩, True.intro⟩, step134811⟩, step134812⟩, True.intro⟩, step134813⟩, True.intro⟩, step134814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35182 : Forces 13 101 9 [1,5,0,3,0,0,8,0,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74974
  decide +kernel

theorem step134815 : Forces 13 101 11 [1,5,0,3,0,0,0,8,4,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134816 : Forces 13 101 11 [1,5,10,3,0,0,0,8,4,0,7,2] [] Required := by
  refine priced 10001 [(1667,p 0x192949226962948),(3333,p 0x294a226962948)] ?_
  decide +kernel

theorem step134817 : Forces 13 101 11 [1,5,0,3,10,0,0,8,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step211180 : Forces 13 101 12 [1,5,0,3,0,10,0,8,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step211181 : Forces 13 101 12 [1,5,11,3,0,10,0,8,4,0,7,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946)] ?_
  decide +kernel

theorem step211182 : Forces 13 101 12 [1,5,0,3,11,10,0,8,4,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step377216 : Forces 13 101 14 [1,5,0,3,0,10,11,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377217 : Forces 13 101 14 [1,5,13,3,0,10,11,8,4,0,7,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step377218 : Forces 13 101 14 [1,5,0,3,13,10,11,8,4,0,7,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step377219 : Forces 13 101 14 [1,5,0,3,0,10,11,8,4,13,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step303746 : Forces 13 101 13 [1,5,0,3,0,10,11,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step377216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377217⟩, True.intro⟩, step377218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211183 : Forces 13 101 12 [1,5,0,3,0,10,11,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step303746
  decide +kernel

theorem step211184 : Forces 13 101 12 [1,5,0,3,0,10,0,8,4,11,7,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134818 : Forces 13 101 11 [1,5,0,3,0,10,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step211180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211181⟩, True.intro⟩, step211182⟩, True.intro⟩, step211183⟩, True.intro⟩, True.intro⟩, step211184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211185 : Forces 13 101 12 [1,5,0,3,0,0,10,8,4,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step211186 : Forces 13 101 12 [1,5,11,3,0,0,10,8,4,0,7,2] [] Required := by
  refine priced 4 [(1,p 0x64a52479a2948),(1,p 0x1a294a)] ?_
  decide +kernel

theorem step211187 : Forces 13 101 12 [1,5,0,3,11,0,10,8,4,0,7,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e4c731439882c518828c2),(2,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step377220 : Forces 13 101 14 [1,5,0,3,0,11,10,8,4,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377221 : Forces 13 101 14 [1,5,13,3,0,11,10,8,4,0,7,2] [] Required := by
  refine collision 0 4 6 9 22 ?_
  decide +kernel

theorem step377222 : Forces 13 101 14 [1,5,0,3,13,11,10,8,4,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step377223 : Forces 13 101 14 [1,5,0,3,0,11,10,8,4,13,7,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step303747 : Forces 13 101 13 [1,5,0,3,0,11,10,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step377220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377221⟩, True.intro⟩, step377222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step211188 : Forces 13 101 12 [1,5,0,3,0,11,10,8,4,0,7,2] [] Required := by
  refine advance 7 9 ?_ step303747
  decide +kernel

theorem step211189 : Forces 13 101 12 [1,5,0,3,0,0,10,8,4,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step134819 : Forces 13 101 11 [1,5,0,3,0,0,10,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step211185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211186⟩, True.intro⟩, step211187⟩, step211188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step211189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134820 : Forces 13 101 11 [1,5,0,3,0,0,0,8,4,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step74975 : Forces 13 101 10 [1,5,0,3,0,0,0,8,4,0,7,2] [] Required := by
  refine splitGap ?_ step134815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134816⟩, True.intro⟩, step134817⟩, step134818⟩, step134819⟩, True.intro⟩, True.intro⟩, step134820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35183 : Forces 13 101 9 [1,5,0,3,0,0,0,8,4,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74975
  decide +kernel

theorem step35184 : Forces 13 101 9 [1,5,0,3,0,0,0,0,4,8,7,2] [] Required := by
  refine priced 10003 [(233,p 0xcaa99e39482c418820c2),(1395,p 0xaa679e314824418820c2),(698,p 0x89e6962948),(232,p 0x1e318c)] ?_
  decide +kernel

theorem step15720 : Forces 13 101 8 [1,5,0,3,0,0,0,0,4,0,7,2] [] Required := by
  refine splitGap ?_ step35178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35179⟩, True.intro⟩, step35180⟩, step35181⟩, step35182⟩, step35183⟩, True.intro⟩, step35184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2890 : Forces 13 101 6 [1,0,5,3,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step2891 : Forces 13 101 6 [1,0,0,3,5,0,0,0,4,0,0,2] [] Required := by
  refine priced 73 [(1,p 0x1964c524caa99262883106962882),(5,p 0x1964c524ca699062873105962882),(2,p 0x1964c524aa678e62873105962882),(4,p 0xc94a50f18c60a1082)] ?_
  decide +kernel

theorem step2892 : Forces 13 101 6 [1,0,0,3,0,5,0,0,4,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step2893 : Forces 13 101 6 [1,0,0,3,0,0,5,0,4,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524c9483933c72905962882),(208,p 0x1964c524a9283933c72905962882),(625,p 0x1964c524a9283933c72905922082),(625,p 0x316b0a1082)] ?_
  decide +kernel

theorem step2894 : Forces 13 101 6 [1,0,0,3,0,0,0,5,4,0,0,2] [] Required := by
  refine priced 5001 [(22,p 0x1964c52462906554c82906962882),(403,p 0x1964c52462905534472906962882),(15,p 0x1964c52462904d33462904922082),(110,p 0x1964a52452904d12c52904922082),(264,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step2895 : Forces 13 101 6 [1,0,0,3,0,0,0,0,4,5,0,2] [] Required := by
  refine priced 9999 [(81,p 0x19316a18b4995533c72905962882),(488,p 0x19316a18b4995533c72905922082),(732,p 0x19316a18b4954cf3c72905922082),(81,p 0x19316a18b4954cf3462905922082),(81,p 0x19316a18b4953cf34629048a1082),(41,p 0x62d618c60a1082)] ?_
  decide +kernel

end Pure13L101

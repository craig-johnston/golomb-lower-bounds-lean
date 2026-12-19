import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step144249 : Forces 13 101 11 [1,4,0,0,0,6,0,8,3,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step315737 : Forces 13 101 13 [1,4,10,0,0,6,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step385643 : Forces 13 101 14 [1,4,10,12,0,6,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step447887 : Forces 13 101 17 [1,4,10,12,13,6,0,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447888 : Forces 13 101 17 [1,4,10,12,13,6,16,8,3,0,7,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step447889 : Forces 13 101 17 [1,4,10,12,13,6,0,8,3,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step440568 : Forces 13 101 16 [1,4,10,12,13,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447888⟩, True.intro⟩, True.intro⟩, step447889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422959 : Forces 13 101 15 [1,4,10,12,13,6,0,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440568
  decide +kernel

theorem step385644 : Forces 13 101 14 [1,4,10,12,13,6,0,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422959
  decide +kernel

theorem step385645 : Forces 13 101 14 [1,4,10,12,0,6,13,8,3,0,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step385646 : Forces 13 101 14 [1,4,10,12,0,6,0,8,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step315738 : Forces 13 101 13 [1,4,10,12,0,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385644⟩, True.intro⟩, step385645⟩, True.intro⟩, True.intro⟩, step385646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385647 : Forces 13 101 14 [1,4,10,0,12,6,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447890 : Forces 13 101 17 [1,4,10,13,12,6,0,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447891 : Forces 13 101 17 [1,4,10,13,12,6,16,8,3,0,7,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step447892 : Forces 13 101 17 [1,4,10,13,12,6,0,8,3,16,7,2] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step440569 : Forces 13 101 16 [1,4,10,13,12,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447891⟩, True.intro⟩, True.intro⟩, step447892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422960 : Forces 13 101 15 [1,4,10,13,12,6,0,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440569
  decide +kernel

theorem step385648 : Forces 13 101 14 [1,4,10,13,12,6,0,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422960
  decide +kernel

theorem step447893 : Forces 13 101 17 [1,4,10,0,12,6,13,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447894 : Forces 13 101 17 [1,4,10,16,12,6,13,8,3,0,7,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step447895 : Forces 13 101 17 [1,4,10,0,12,6,13,8,3,16,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step440570 : Forces 13 101 16 [1,4,10,0,12,6,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422961 : Forces 13 101 15 [1,4,10,0,12,6,13,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440570
  decide +kernel

theorem step385649 : Forces 13 101 14 [1,4,10,0,12,6,13,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422961
  decide +kernel

theorem step385650 : Forces 13 101 14 [1,4,10,0,12,6,0,8,3,13,7,2] [] Required := by
  refine priced 8 [(1,p 0x992730839468a41842082102),(1,p 0x2108)] ?_
  decide +kernel

theorem step315739 : Forces 13 101 13 [1,4,10,0,12,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385648⟩, True.intro⟩, True.intro⟩, step385649⟩, True.intro⟩, True.intro⟩, step385650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385651 : Forces 13 101 14 [1,4,10,0,0,6,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step385652 : Forces 13 101 14 [1,4,10,13,0,6,12,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step447896 : Forces 13 101 17 [1,4,10,0,13,6,12,8,3,0,7,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447897 : Forces 13 101 17 [1,4,10,16,13,6,12,8,3,0,7,2] [] Required := by
  refine collision 3 5 5 9 29 ?_
  decide +kernel

theorem step447898 : Forces 13 101 17 [1,4,10,0,13,6,12,8,3,16,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step440571 : Forces 13 101 16 [1,4,10,0,13,6,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step447896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422962 : Forces 13 101 15 [1,4,10,0,13,6,12,8,3,0,7,2] [] Required := by
  refine advance 0 3 ?_ step440571
  decide +kernel

theorem step385653 : Forces 13 101 14 [1,4,10,0,13,6,12,8,3,0,7,2] [] Required := by
  refine advance 1 3 ?_ step422962
  decide +kernel

theorem step385654 : Forces 13 101 14 [1,4,10,0,0,6,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315740 : Forces 13 101 13 [1,4,10,0,0,6,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385652⟩, step385653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315741 : Forces 13 101 13 [1,4,10,0,0,6,0,8,3,12,7,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step222411 : Forces 13 101 12 [1,4,10,0,0,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315738⟩, step315739⟩, True.intro⟩, step315740⟩, True.intro⟩, True.intro⟩, step315741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144250 : Forces 13 101 11 [1,4,10,0,0,6,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222411
  decide +kernel

theorem step315742 : Forces 13 101 13 [1,4,0,10,0,6,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385655 : Forces 13 101 14 [1,4,12,10,0,6,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step422963 : Forces 13 101 15 [1,4,12,10,13,6,0,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422964 : Forces 13 101 15 [1,4,12,10,13,6,14,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step422965 : Forces 13 101 15 [1,4,12,10,13,6,0,8,3,14,7,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step385656 : Forces 13 101 14 [1,4,12,10,13,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422964⟩, True.intro⟩, True.intro⟩, step422965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385657 : Forces 13 101 14 [1,4,12,10,0,6,13,8,3,0,7,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step385658 : Forces 13 101 14 [1,4,12,10,0,6,0,8,3,13,7,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step315743 : Forces 13 101 13 [1,4,12,10,0,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385656⟩, True.intro⟩, step385657⟩, True.intro⟩, True.intro⟩, step385658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385659 : Forces 13 101 14 [1,4,0,10,12,6,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385660 : Forces 13 101 14 [1,4,13,10,12,6,0,8,3,0,7,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step422966 : Forces 13 101 15 [1,4,0,10,12,6,13,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422967 : Forces 13 101 15 [1,4,14,10,12,6,13,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step422968 : Forces 13 101 15 [1,4,0,10,12,6,13,8,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step385661 : Forces 13 101 14 [1,4,0,10,12,6,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385662 : Forces 13 101 14 [1,4,0,10,12,6,0,8,3,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step315744 : Forces 13 101 13 [1,4,0,10,12,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385660⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385661⟩, True.intro⟩, True.intro⟩, step385662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385663 : Forces 13 101 14 [1,4,0,10,0,6,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385664 : Forces 13 101 14 [1,4,13,10,0,6,12,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step385665 : Forces 13 101 14 [1,4,0,10,13,6,12,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step385666 : Forces 13 101 14 [1,4,0,10,0,6,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315745 : Forces 13 101 13 [1,4,0,10,0,6,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385664⟩, True.intro⟩, step385665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315746 : Forces 13 101 13 [1,4,0,10,0,6,0,8,3,12,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step222412 : Forces 13 101 12 [1,4,0,10,0,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315743⟩, True.intro⟩, step315744⟩, True.intro⟩, step315745⟩, True.intro⟩, True.intro⟩, step315746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144251 : Forces 13 101 11 [1,4,0,10,0,6,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222412
  decide +kernel

theorem step315747 : Forces 13 101 13 [1,4,0,0,10,6,0,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step315748 : Forces 13 101 13 [1,4,12,0,10,6,0,8,3,0,7,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step385667 : Forces 13 101 14 [1,4,0,12,10,6,0,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step422969 : Forces 13 101 15 [1,4,13,12,10,6,0,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step422970 : Forces 13 101 15 [1,4,13,12,10,6,14,8,3,0,7,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step422971 : Forces 13 101 15 [1,4,13,12,10,6,0,8,3,14,7,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step385668 : Forces 13 101 14 [1,4,13,12,10,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422970⟩, True.intro⟩, True.intro⟩, step422971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422972 : Forces 13 101 15 [1,4,0,12,10,6,13,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422973 : Forces 13 101 15 [1,4,14,12,10,6,13,8,3,0,7,2] [] Required := by
  refine collision 1 4 5 9 30 ?_
  decide +kernel

theorem step422974 : Forces 13 101 15 [1,4,0,12,10,6,13,8,3,14,7,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step385669 : Forces 13 101 14 [1,4,0,12,10,6,13,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385670 : Forces 13 101 14 [1,4,0,12,10,6,0,8,3,13,7,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step315749 : Forces 13 101 13 [1,4,0,12,10,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385669⟩, True.intro⟩, True.intro⟩, step385670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385671 : Forces 13 101 14 [1,4,0,0,10,6,12,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step385672 : Forces 13 101 14 [1,4,13,0,10,6,12,8,3,0,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step385673 : Forces 13 101 14 [1,4,0,13,10,6,12,8,3,0,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step385674 : Forces 13 101 14 [1,4,0,0,10,6,12,8,3,13,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step315750 : Forces 13 101 13 [1,4,0,0,10,6,12,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385672⟩, step385673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315751 : Forces 13 101 13 [1,4,0,0,10,6,0,8,3,12,7,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c418820c2),(1,p 0x1218c6)] ?_
  decide +kernel

theorem step222413 : Forces 13 101 12 [1,4,0,0,10,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315748⟩, step315749⟩, True.intro⟩, True.intro⟩, step315750⟩, True.intro⟩, True.intro⟩, step315751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144252 : Forces 13 101 11 [1,4,0,0,10,6,0,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222413
  decide +kernel

theorem step315752 : Forces 13 101 13 [1,4,0,0,0,6,10,8,3,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step315753 : Forces 13 101 13 [1,4,12,0,0,6,10,8,3,0,7,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step385675 : Forces 13 101 14 [1,4,0,12,0,6,10,8,3,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385676 : Forces 13 101 14 [1,4,13,12,0,6,10,8,3,0,7,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step422975 : Forces 13 101 15 [1,4,0,12,13,6,10,8,3,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step422976 : Forces 13 101 15 [1,4,14,12,13,6,10,8,3,0,7,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step422977 : Forces 13 101 15 [1,4,0,12,13,6,10,8,3,14,7,2] [] Required := by
  refine collision 6 9 9 11 21 ?_
  decide +kernel

theorem step385677 : Forces 13 101 14 [1,4,0,12,13,6,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step422975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385678 : Forces 13 101 14 [1,4,0,12,0,6,10,8,3,13,7,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step315754 : Forces 13 101 13 [1,4,0,12,0,6,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step385675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385676⟩, True.intro⟩, step385677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315755 : Forces 13 101 13 [1,4,0,0,12,6,10,8,3,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step315756 : Forces 13 101 13 [1,4,0,0,0,6,10,8,3,12,7,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222414 : Forces 13 101 12 [1,4,0,0,0,6,10,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step315752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315753⟩, step315754⟩, step315755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144253 : Forces 13 101 11 [1,4,0,0,0,6,10,8,3,0,7,2] [] Required := by
  refine advance 7 9 ?_ step222414
  decide +kernel

theorem step144254 : Forces 13 101 11 [1,4,0,0,0,6,0,8,3,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step83377 : Forces 13 101 10 [1,4,0,0,0,6,0,8,3,0,7,2] [] Required := by
  refine splitGap ?_ step144249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144250⟩, step144251⟩, step144252⟩, True.intro⟩, step144253⟩, True.intro⟩, True.intro⟩, step144254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40018 : Forces 13 101 9 [1,4,0,0,0,6,0,8,3,0,7,2] [] Required := by
  refine advance 10 12 ?_ step83377
  decide +kernel

theorem step40019 : Forces 13 101 9 [1,4,0,0,0,6,0,0,3,8,7,2] [] Required := by
  refine priced 3 [(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step18020 : Forces 13 101 8 [1,4,0,0,0,0,6,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step40020 : Forces 13 101 9 [1,4,7,0,0,0,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step40021 : Forces 13 101 9 [1,4,7,8,0,0,6,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step83378 : Forces 13 101 10 [1,4,7,0,8,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83379 : Forces 13 101 10 [1,4,7,9,8,0,6,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step144255 : Forces 13 101 11 [1,4,7,0,8,9,6,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144256 : Forces 13 101 11 [1,4,7,10,8,9,6,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step144257 : Forces 13 101 11 [1,4,7,0,8,9,6,10,3,0,0,2] [] Required := by
  refine priced 10001 [(208,p 0x1964c5246290314718a30c51499041882084102),(313,p 0x1964c5246290314714a30a51488c41852082902),(1875,p 0x64a5282108)] ?_
  decide +kernel

theorem step144258 : Forces 13 101 11 [1,4,7,0,8,9,6,0,3,10,0,2] [] Required := by
  refine priced 10005 [(370,p 0x19316a18b499290714830941478e41862083102),(186,p 0x19316a18b499290714830941478c41852082902),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step144259 : Forces 13 101 11 [1,4,7,0,8,9,6,0,3,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step83380 : Forces 13 101 10 [1,4,7,0,8,9,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144257⟩, True.intro⟩, step144258⟩, step144259⟩, True.intro⟩
  decide +kernel

theorem step83381 : Forces 13 101 10 [1,4,7,0,8,0,6,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83382 : Forces 13 101 10 [1,4,7,0,8,0,6,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83383 : Forces 13 101 10 [1,4,7,0,8,0,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40022 : Forces 13 101 9 [1,4,7,0,8,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83379⟩, True.intro⟩, step83380⟩, True.intro⟩, step83381⟩, True.intro⟩, step83382⟩, step83383⟩, True.intro⟩
  decide +kernel

theorem step83384 : Forces 13 101 10 [1,4,7,0,0,8,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83385 : Forces 13 101 10 [1,4,7,9,0,8,6,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a489420314a)] ?_
  decide +kernel

theorem step144260 : Forces 13 101 11 [1,4,7,0,9,8,6,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144261 : Forces 13 101 11 [1,4,7,10,9,8,6,0,3,0,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step144262 : Forces 13 101 11 [1,4,7,0,9,8,6,10,3,0,0,2] [] Required := by
  refine priced 10001 [(208,p 0x1964c5246290314718a30c51499041882084102),(313,p 0x1964c5246290314714a30a51488c41852082902),(1875,p 0x64a5282108)] ?_
  decide +kernel

theorem step144263 : Forces 13 101 11 [1,4,7,0,9,8,6,0,3,10,0,2] [] Required := by
  refine priced 10005 [(370,p 0x19316a18b499290714830941478e41862083102),(186,p 0x19316a18b499290714830941478c41852082902),(2777,p 0x18b5884202108)] ?_
  decide +kernel

theorem step144264 : Forces 13 101 11 [1,4,7,0,9,8,6,0,3,0,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step83386 : Forces 13 101 10 [1,4,7,0,9,8,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144262⟩, True.intro⟩, step144263⟩, step144264⟩, True.intro⟩
  decide +kernel

theorem step83387 : Forces 13 101 10 [1,4,7,0,0,8,6,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83388 : Forces 13 101 10 [1,4,7,0,0,8,6,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83389 : Forces 13 101 10 [1,4,7,0,0,8,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40023 : Forces 13 101 9 [1,4,7,0,0,8,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83385⟩, step83386⟩, True.intro⟩, True.intro⟩, step83387⟩, True.intro⟩, step83388⟩, step83389⟩, True.intro⟩
  decide +kernel

theorem step40024 : Forces 13 101 9 [1,4,7,0,0,0,6,8,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step40025 : Forces 13 101 9 [1,4,7,0,0,0,6,0,3,8,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step83390 : Forces 13 101 10 [1,4,7,0,0,0,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step83391 : Forces 13 101 10 [1,4,7,9,0,0,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x3262924c941c89e3148),(357,p 0x2a52924c941c7962948)] ?_
  decide +kernel

theorem step385679 : Forces 13 101 14 [1,4,7,0,9,0,6,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step385680 : Forces 13 101 14 [1,4,7,13,9,0,6,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step422978 : Forces 13 101 15 [1,4,7,0,9,13,6,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440572 : Forces 13 101 16 [1,4,7,14,9,13,6,0,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step440573 : Forces 13 101 16 [1,4,7,14,9,13,6,15,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step440574 : Forces 13 101 16 [1,4,7,14,9,13,6,0,3,15,8,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step422979 : Forces 13 101 15 [1,4,7,14,9,13,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step440572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440573⟩, True.intro⟩, step440574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440575 : Forces 13 101 16 [1,4,7,0,9,13,6,14,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440576 : Forces 13 101 16 [1,4,7,15,9,13,6,14,3,0,8,2] [] Required := by
  refine collision 0 5 5 9 36 ?_
  decide +kernel

theorem step440577 : Forces 13 101 16 [1,4,7,0,9,13,6,14,3,15,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step422980 : Forces 13 101 15 [1,4,7,0,9,13,6,14,3,0,8,2] [] Required := by
  refine splitGap ?_ step440575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422981 : Forces 13 101 15 [1,4,7,0,9,13,6,0,3,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step385681 : Forces 13 101 14 [1,4,7,0,9,13,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422980⟩, True.intro⟩, step422981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422982 : Forces 13 101 15 [1,4,7,0,9,0,6,13,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440578 : Forces 13 101 16 [1,4,7,14,9,0,6,13,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step440579 : Forces 13 101 16 [1,4,7,14,9,15,6,13,3,0,8,2] [] Required := by
  refine collision 1 5 5 8 34 ?_
  decide +kernel

theorem step440580 : Forces 13 101 16 [1,4,7,14,9,0,6,13,3,15,8,2] [] Required := by
  refine collision 1 4 9 12 25 ?_
  decide +kernel

theorem step422983 : Forces 13 101 15 [1,4,7,14,9,0,6,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step440578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440581 : Forces 13 101 16 [1,4,7,0,9,14,6,13,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step440582 : Forces 13 101 16 [1,4,7,15,9,14,6,13,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step440583 : Forces 13 101 16 [1,4,7,0,9,14,6,13,3,15,8,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step422984 : Forces 13 101 15 [1,4,7,0,9,14,6,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step440581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422985 : Forces 13 101 15 [1,4,7,0,9,0,6,13,3,14,8,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step385682 : Forces 13 101 14 [1,4,7,0,9,0,6,13,3,0,8,2] [] Required := by
  refine splitGap ?_ step422982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422983⟩, True.intro⟩, step422984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385683 : Forces 13 101 14 [1,4,7,0,9,0,6,0,3,13,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step315757 : Forces 13 101 13 [1,4,7,0,9,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385680⟩, True.intro⟩, step385681⟩, True.intro⟩, step385682⟩, True.intro⟩, step385683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222415 : Forces 13 101 12 [1,4,7,0,9,0,6,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315757
  decide +kernel

theorem step144265 : Forces 13 101 11 [1,4,7,0,9,0,6,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222415
  decide +kernel

theorem step83392 : Forces 13 101 10 [1,4,7,0,9,0,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144265
  decide +kernel

theorem step385684 : Forces 13 101 14 [1,4,7,0,0,9,6,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step422986 : Forces 13 101 15 [1,4,7,13,0,9,6,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step447899 : Forces 13 101 17 [1,4,7,13,14,9,6,0,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447900 : Forces 13 101 17 [1,4,7,13,14,9,6,16,3,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step447901 : Forces 13 101 17 [1,4,7,13,14,9,6,0,3,16,8,2] [] Required := by
  refine collision 1 4 9 11 24 ?_
  decide +kernel

theorem step440584 : Forces 13 101 16 [1,4,7,13,14,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step447899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447900⟩, True.intro⟩, step447901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422987 : Forces 13 101 15 [1,4,7,13,14,9,6,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440584
  decide +kernel

theorem step422988 : Forces 13 101 15 [1,4,7,13,0,9,6,14,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step422989 : Forces 13 101 15 [1,4,7,13,0,9,6,0,3,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step385685 : Forces 13 101 14 [1,4,7,13,0,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422987⟩, True.intro⟩, True.intro⟩, step422988⟩, True.intro⟩, step422989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422990 : Forces 13 101 15 [1,4,7,0,13,9,6,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447902 : Forces 13 101 17 [1,4,7,14,13,9,6,0,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447903 : Forces 13 101 17 [1,4,7,14,13,9,6,16,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step447904 : Forces 13 101 17 [1,4,7,14,13,9,6,0,3,16,8,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step440585 : Forces 13 101 16 [1,4,7,14,13,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step447902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447903⟩, True.intro⟩, step447904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422991 : Forces 13 101 15 [1,4,7,14,13,9,6,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440585
  decide +kernel

theorem step422992 : Forces 13 101 15 [1,4,7,0,13,9,6,14,3,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step422993 : Forces 13 101 15 [1,4,7,0,13,9,6,0,3,14,8,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step385686 : Forces 13 101 14 [1,4,7,0,13,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422992⟩, True.intro⟩, step422993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385687 : Forces 13 101 14 [1,4,7,0,0,9,6,13,3,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x152949162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step385688 : Forces 13 101 14 [1,4,7,0,0,9,6,0,3,13,8,2] [] Required := by
  refine priced 2 [(1,p 0x2508162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step315758 : Forces 13 101 13 [1,4,7,0,0,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385685⟩, step385686⟩, True.intro⟩, True.intro⟩, step385687⟩, True.intro⟩, step385688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222416 : Forces 13 101 12 [1,4,7,0,0,9,6,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315758
  decide +kernel

theorem step144266 : Forces 13 101 11 [1,4,7,0,0,9,6,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222416
  decide +kernel

theorem step83393 : Forces 13 101 10 [1,4,7,0,0,9,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144266
  decide +kernel

theorem step83394 : Forces 13 101 10 [1,4,7,0,0,0,6,9,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83395 : Forces 13 101 10 [1,4,7,0,0,0,6,0,3,9,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step40026 : Forces 13 101 9 [1,4,7,0,0,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83391⟩, step83392⟩, step83393⟩, True.intro⟩, step83394⟩, True.intro⟩, step83395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18021 : Forces 13 101 8 [1,4,7,0,0,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40021⟩, step40022⟩, step40023⟩, True.intro⟩, step40024⟩, True.intro⟩, step40025⟩, step40026⟩, True.intro⟩
  decide +kernel

theorem step40027 : Forces 13 101 9 [1,4,0,7,0,0,6,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step40028 : Forces 13 101 9 [1,4,8,7,0,0,6,0,3,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x65931492a4a0e4cf18a40a51852882942),(715,p 0xcb262924c941c89e3148),(357,p 0xcaa52924c941c7962948)] ?_
  decide +kernel

theorem step83396 : Forces 13 101 10 [1,4,0,7,8,0,6,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83397 : Forces 13 101 10 [1,4,9,7,8,0,6,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83398 : Forces 13 101 10 [1,4,0,7,8,9,6,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83399 : Forces 13 101 10 [1,4,0,7,8,0,6,9,3,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step83400 : Forces 13 101 10 [1,4,0,7,8,0,6,0,3,9,0,2] [] Required := by
  refine priced 7 [(1,p 0x3262d431692a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step144267 : Forces 13 101 11 [1,4,0,7,8,0,6,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144268 : Forces 13 101 11 [1,4,10,7,8,0,6,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step315759 : Forces 13 101 13 [1,4,0,7,8,10,6,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315760 : Forces 13 101 13 [1,4,12,7,8,10,6,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315761 : Forces 13 101 13 [1,4,0,7,8,10,6,12,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315762 : Forces 13 101 13 [1,4,0,7,8,10,6,0,3,12,9,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step222417 : Forces 13 101 12 [1,4,0,7,8,10,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315761⟩, True.intro⟩, step315762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144269 : Forces 13 101 11 [1,4,0,7,8,10,6,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222417
  decide +kernel

theorem step144270 : Forces 13 101 11 [1,4,0,7,8,0,6,10,3,0,9,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step315763 : Forces 13 101 13 [1,4,0,7,8,0,6,0,3,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315764 : Forces 13 101 13 [1,4,12,7,8,0,6,0,3,10,9,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step422994 : Forces 13 101 15 [1,4,0,7,8,12,6,0,3,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step422995 : Forces 13 101 15 [1,4,14,7,8,12,6,0,3,10,9,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step422996 : Forces 13 101 15 [1,4,0,7,8,12,6,14,3,10,9,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step385689 : Forces 13 101 14 [1,4,0,7,8,12,6,0,3,10,9,2] [] Required := by
  refine splitGap ?_ step422994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422996⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315765 : Forces 13 101 13 [1,4,0,7,8,12,6,0,3,10,9,2] [] Required := by
  refine advance 8 10 ?_ step385689
  decide +kernel

theorem step315766 : Forces 13 101 13 [1,4,0,7,8,0,6,12,3,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222418 : Forces 13 101 12 [1,4,0,7,8,0,6,0,3,10,9,2] [] Required := by
  refine splitGap ?_ step315763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315764⟩, True.intro⟩, True.intro⟩, step315765⟩, True.intro⟩, step315766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144271 : Forces 13 101 11 [1,4,0,7,8,0,6,0,3,10,9,2] [] Required := by
  refine advance 10 12 ?_ step222418
  decide +kernel

theorem step83401 : Forces 13 101 10 [1,4,0,7,8,0,6,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144268⟩, True.intro⟩, True.intro⟩, step144269⟩, True.intro⟩, step144270⟩, True.intro⟩, step144271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40029 : Forces 13 101 9 [1,4,0,7,8,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83397⟩, True.intro⟩, True.intro⟩, step83398⟩, True.intro⟩, step83399⟩, True.intro⟩, step83400⟩, step83401⟩, True.intro⟩
  decide +kernel

theorem step40030 : Forces 13 101 9 [1,4,0,7,0,8,6,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step40031 : Forces 13 101 9 [1,4,0,7,0,0,6,8,3,0,0,2] [] Required := by
  refine priced 9997 [(816,p 0x659314918a40a51c9a239482c518828c2),(204,p 0x32c98a48a52099e31482c418820c2),(204,p 0x1954a52489a294824418820c2),(409,p 0xc5ac318c)] ?_
  decide +kernel

theorem step40032 : Forces 13 101 9 [1,4,0,7,0,0,6,0,3,8,0,2] [] Required := by
  refine priced 10000 [(234,p 0x64c5a862d264a41c99e39482c518828c2),(235,p 0x64c5a862d264a41c99e39482c418820c2),(625,p 0x64c5a862d254941c89e39482c418820c2),(312,p 0x64c5a862d254941c79e314824418820c2),(313,p 0x316b1a294a)] ?_
  decide +kernel

theorem step83402 : Forces 13 101 10 [1,4,0,7,0,0,6,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step83403 : Forces 13 101 10 [1,4,9,7,0,0,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x3262924c941c89e3148),(357,p 0x2a52924c941c7962948)] ?_
  decide +kernel

theorem step222419 : Forces 13 101 12 [1,4,0,7,9,0,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step222420 : Forces 13 101 12 [1,4,11,7,9,0,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step315767 : Forces 13 101 13 [1,4,0,7,9,11,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315768 : Forces 13 101 13 [1,4,12,7,9,11,6,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315769 : Forces 13 101 13 [1,4,0,7,9,11,6,12,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315770 : Forces 13 101 13 [1,4,0,7,9,11,6,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step222421 : Forces 13 101 12 [1,4,0,7,9,11,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315769⟩, True.intro⟩, step315770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222422 : Forces 13 101 12 [1,4,0,7,9,0,6,11,3,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step315771 : Forces 13 101 13 [1,4,0,7,9,0,6,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step315772 : Forces 13 101 13 [1,4,12,7,9,0,6,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step315773 : Forces 13 101 13 [1,4,0,7,9,12,6,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step315774 : Forces 13 101 13 [1,4,0,7,9,0,6,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222423 : Forces 13 101 12 [1,4,0,7,9,0,6,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315772⟩, True.intro⟩, True.intro⟩, step315773⟩, True.intro⟩, step315774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144272 : Forces 13 101 11 [1,4,0,7,9,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222420⟩, True.intro⟩, True.intro⟩, step222421⟩, True.intro⟩, step222422⟩, True.intro⟩, step222423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83404 : Forces 13 101 10 [1,4,0,7,9,0,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144272
  decide +kernel

theorem step222424 : Forces 13 101 12 [1,4,0,7,0,9,6,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222425 : Forces 13 101 12 [1,4,11,7,0,9,6,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step315775 : Forces 13 101 13 [1,4,0,7,11,9,6,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315776 : Forces 13 101 13 [1,4,12,7,11,9,6,0,3,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step315777 : Forces 13 101 13 [1,4,0,7,11,9,6,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315778 : Forces 13 101 13 [1,4,0,7,11,9,6,0,3,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step222426 : Forces 13 101 12 [1,4,0,7,11,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315777⟩, True.intro⟩, step315778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315779 : Forces 13 101 13 [1,4,0,7,0,9,6,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315780 : Forces 13 101 13 [1,4,12,7,0,9,6,11,3,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step315781 : Forces 13 101 13 [1,4,0,7,12,9,6,11,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step315782 : Forces 13 101 13 [1,4,0,7,0,9,6,11,3,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step222427 : Forces 13 101 12 [1,4,0,7,0,9,6,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315780⟩, True.intro⟩, step315781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315783 : Forces 13 101 13 [1,4,0,7,0,9,6,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315784 : Forces 13 101 13 [1,4,12,7,0,9,6,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step315785 : Forces 13 101 13 [1,4,0,7,12,9,6,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step315786 : Forces 13 101 13 [1,4,0,7,0,9,6,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step222428 : Forces 13 101 12 [1,4,0,7,0,9,6,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315784⟩, True.intro⟩, step315785⟩, True.intro⟩, True.intro⟩, step315786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144273 : Forces 13 101 11 [1,4,0,7,0,9,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222425⟩, True.intro⟩, step222426⟩, True.intro⟩, True.intro⟩, step222427⟩, True.intro⟩, step222428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83405 : Forces 13 101 10 [1,4,0,7,0,9,6,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144273
  decide +kernel

theorem step222429 : Forces 13 101 12 [1,4,0,7,0,0,6,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step222430 : Forces 13 101 12 [1,4,11,7,0,0,6,9,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 18 ?_
  decide +kernel

theorem step222431 : Forces 13 101 12 [1,4,0,7,11,0,6,9,3,0,8,2] [] Required := by
  refine collision 3 5 6 9 18 ?_
  decide +kernel

theorem step385690 : Forces 13 101 14 [1,4,0,7,0,11,6,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385691 : Forces 13 101 14 [1,4,13,7,0,11,6,9,3,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step385692 : Forces 13 101 14 [1,4,0,7,13,11,6,9,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step385693 : Forces 13 101 14 [1,4,0,7,0,11,6,9,3,13,8,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step315787 : Forces 13 101 13 [1,4,0,7,0,11,6,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385691⟩, True.intro⟩, step385692⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222432 : Forces 13 101 12 [1,4,0,7,0,11,6,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315787
  decide +kernel

theorem step222433 : Forces 13 101 12 [1,4,0,7,0,0,6,9,3,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step144274 : Forces 13 101 11 [1,4,0,7,0,0,6,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222430⟩, True.intro⟩, step222431⟩, step222432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83406 : Forces 13 101 10 [1,4,0,7,0,0,6,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144274
  decide +kernel

theorem step83407 : Forces 13 101 10 [1,4,0,7,0,0,6,0,3,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step40033 : Forces 13 101 9 [1,4,0,7,0,0,6,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83403⟩, True.intro⟩, step83404⟩, step83405⟩, True.intro⟩, step83406⟩, True.intro⟩, step83407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18022 : Forces 13 101 8 [1,4,0,7,0,0,6,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40028⟩, True.intro⟩, step40029⟩, step40030⟩, True.intro⟩, step40031⟩, True.intro⟩, step40032⟩, step40033⟩, True.intro⟩
  decide +kernel

end Pure13L101

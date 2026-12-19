import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step45032 : Forces 13 101 9 [2,1,0,7,0,0,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step45033 : Forces 13 101 9 [2,1,8,7,0,0,0,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step92837 : Forces 13 101 10 [2,1,0,7,8,0,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step92838 : Forces 13 101 10 [2,1,9,7,8,0,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92839 : Forces 13 101 10 [2,1,0,7,8,9,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92840 : Forces 13 101 10 [2,1,0,7,8,0,9,5,0,0,6,4] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a0524e4c8314418834618828c2),(263,p 0x1964c4a0524e4c831441882c518828c2),(527,p 0x1964b4a04a4e44831439882c518828c2),(526,p 0x5294)] ?_
  decide +kernel

theorem step92841 : Forces 13 101 10 [2,1,0,7,8,0,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step92842 : Forces 13 101 10 [2,1,0,7,8,0,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step45034 : Forces 13 101 9 [2,1,0,7,8,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92838⟩, True.intro⟩, True.intro⟩, step92839⟩, step92840⟩, True.intro⟩, step92841⟩, step92842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92843 : Forces 13 101 10 [2,1,0,7,0,8,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92844 : Forces 13 101 10 [2,1,9,7,0,8,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92845 : Forces 13 101 10 [2,1,0,7,9,8,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step237700 : Forces 13 101 12 [2,1,0,7,0,8,9,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237701 : Forces 13 101 12 [2,1,11,7,0,8,9,5,0,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step333130 : Forces 13 101 13 [2,1,0,7,11,8,9,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333131 : Forces 13 101 13 [2,1,12,7,11,8,9,5,0,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step333132 : Forces 13 101 13 [2,1,0,7,11,8,9,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333133 : Forces 13 101 13 [2,1,0,7,11,8,9,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237702 : Forces 13 101 12 [2,1,0,7,11,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step333130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333132⟩, step333133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333134 : Forces 13 101 13 [2,1,0,7,0,8,9,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333135 : Forces 13 101 13 [2,1,12,7,0,8,9,5,11,0,6,4] [] Required := by
  refine collision 0 4 5 8 22 ?_
  decide +kernel

theorem step333136 : Forces 13 101 13 [2,1,0,7,12,8,9,5,11,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333137 : Forces 13 101 13 [2,1,0,7,0,8,9,5,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237703 : Forces 13 101 12 [2,1,0,7,0,8,9,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step333134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333135⟩, True.intro⟩, step333136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237704 : Forces 13 101 12 [2,1,0,7,0,8,9,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155932 : Forces 13 101 11 [2,1,0,7,0,8,9,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237701⟩, True.intro⟩, step237702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237703⟩, step237704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92846 : Forces 13 101 10 [2,1,0,7,0,8,9,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155932
  decide +kernel

theorem step237705 : Forces 13 101 12 [2,1,0,7,0,8,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237706 : Forces 13 101 12 [2,1,11,7,0,8,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237707 : Forces 13 101 12 [2,1,0,7,11,8,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333138 : Forces 13 101 13 [2,1,0,7,0,8,11,5,9,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333139 : Forces 13 101 13 [2,1,12,7,0,8,11,5,9,0,6,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step333140 : Forces 13 101 13 [2,1,0,7,12,8,11,5,9,0,6,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step333141 : Forces 13 101 13 [2,1,0,7,0,8,11,5,9,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237708 : Forces 13 101 12 [2,1,0,7,0,8,11,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step333138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333139⟩, True.intro⟩, step333140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237709 : Forces 13 101 12 [2,1,0,7,0,8,0,5,9,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155933 : Forces 13 101 11 [2,1,0,7,0,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step237705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237706⟩, True.intro⟩, step237707⟩, True.intro⟩, step237708⟩, True.intro⟩, True.intro⟩, step237709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92847 : Forces 13 101 10 [2,1,0,7,0,8,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155933
  decide +kernel

theorem step237710 : Forces 13 101 12 [2,1,0,7,0,8,0,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237711 : Forces 13 101 12 [2,1,11,7,0,8,0,5,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step237712 : Forces 13 101 12 [2,1,0,7,11,8,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step237713 : Forces 13 101 12 [2,1,0,7,0,8,11,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step237714 : Forces 13 101 12 [2,1,0,7,0,8,0,5,11,9,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155934 : Forces 13 101 11 [2,1,0,7,0,8,0,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237711⟩, True.intro⟩, step237712⟩, True.intro⟩, step237713⟩, True.intro⟩, step237714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92848 : Forces 13 101 10 [2,1,0,7,0,8,0,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155934
  decide +kernel

theorem step45035 : Forces 13 101 9 [2,1,0,7,0,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92844⟩, True.intro⟩, step92845⟩, True.intro⟩, step92846⟩, True.intro⟩, step92847⟩, step92848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92849 : Forces 13 101 10 [2,1,0,7,0,0,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92850 : Forces 13 101 10 [2,1,9,7,0,0,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237715 : Forces 13 101 12 [2,1,0,7,9,0,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237716 : Forces 13 101 12 [2,1,11,7,9,0,8,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step237717 : Forces 13 101 12 [2,1,0,7,9,11,8,5,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237718 : Forces 13 101 12 [2,1,0,7,9,0,8,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step333142 : Forces 13 101 13 [2,1,0,7,9,0,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333143 : Forces 13 101 13 [2,1,12,7,9,0,8,5,0,11,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step333144 : Forces 13 101 13 [2,1,0,7,9,12,8,5,0,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step333145 : Forces 13 101 13 [2,1,0,7,9,0,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step237719 : Forces 13 101 12 [2,1,0,7,9,0,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step333142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333143⟩, True.intro⟩, True.intro⟩, step333144⟩, True.intro⟩, True.intro⟩, step333145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155935 : Forces 13 101 11 [2,1,0,7,9,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237716⟩, True.intro⟩, True.intro⟩, step237717⟩, True.intro⟩, True.intro⟩, step237718⟩, step237719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92851 : Forces 13 101 10 [2,1,0,7,9,0,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155935
  decide +kernel

theorem step237720 : Forces 13 101 12 [2,1,0,7,0,9,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step237721 : Forces 13 101 12 [2,1,11,7,0,9,8,5,0,0,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a0314a),(3334,p 0x94a4294a)] ?_
  decide +kernel

theorem step333146 : Forces 13 101 13 [2,1,0,7,11,9,8,5,0,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step333147 : Forces 13 101 13 [2,1,12,7,11,9,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step333148 : Forces 13 101 13 [2,1,0,7,11,9,8,5,12,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333149 : Forces 13 101 13 [2,1,0,7,11,9,8,5,0,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237722 : Forces 13 101 12 [2,1,0,7,11,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step333146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333148⟩, step333149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333150 : Forces 13 101 13 [2,1,0,7,0,9,8,5,11,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333151 : Forces 13 101 13 [2,1,12,7,0,9,8,5,11,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step333152 : Forces 13 101 13 [2,1,0,7,12,9,8,5,11,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step333153 : Forces 13 101 13 [2,1,0,7,0,9,8,5,11,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step237723 : Forces 13 101 12 [2,1,0,7,0,9,8,5,11,0,6,4] [] Required := by
  refine splitGap ?_ step333150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333151⟩, True.intro⟩, step333152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237724 : Forces 13 101 12 [2,1,0,7,0,9,8,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155936 : Forces 13 101 11 [2,1,0,7,0,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237721⟩, True.intro⟩, step237722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237723⟩, step237724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92852 : Forces 13 101 10 [2,1,0,7,0,9,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155936
  decide +kernel

theorem step92853 : Forces 13 101 10 [2,1,0,7,0,0,8,5,9,0,6,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step237725 : Forces 13 101 12 [2,1,0,7,0,0,8,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step237726 : Forces 13 101 12 [2,1,11,7,0,0,8,5,0,9,6,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step333154 : Forces 13 101 13 [2,1,0,7,11,0,8,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333155 : Forces 13 101 13 [2,1,12,7,11,0,8,5,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step429063 : Forces 13 101 15 [2,1,0,7,11,12,8,5,0,9,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429064 : Forces 13 101 15 [2,1,14,7,11,12,8,5,0,9,6,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step429065 : Forces 13 101 15 [2,1,0,7,11,12,8,5,14,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step395910 : Forces 13 101 14 [2,1,0,7,11,12,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step429063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429064⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333156 : Forces 13 101 13 [2,1,0,7,11,12,8,5,0,9,6,4] [] Required := by
  refine advance 6 8 ?_ step395910
  decide +kernel

theorem step333157 : Forces 13 101 13 [2,1,0,7,11,0,8,5,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237727 : Forces 13 101 12 [2,1,0,7,11,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step333154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333155⟩, True.intro⟩, True.intro⟩, step333156⟩, True.intro⟩, True.intro⟩, step333157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237728 : Forces 13 101 12 [2,1,0,7,0,11,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step237729 : Forces 13 101 12 [2,1,0,7,0,0,8,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step155937 : Forces 13 101 11 [2,1,0,7,0,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237726⟩, True.intro⟩, step237727⟩, step237728⟩, True.intro⟩, True.intro⟩, step237729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92854 : Forces 13 101 10 [2,1,0,7,0,0,8,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155937
  decide +kernel

theorem step45036 : Forces 13 101 9 [2,1,0,7,0,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92850⟩, True.intro⟩, step92851⟩, step92852⟩, True.intro⟩, True.intro⟩, step92853⟩, step92854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92855 : Forces 13 101 10 [2,1,0,7,0,0,0,5,8,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step92856 : Forces 13 101 10 [2,1,9,7,0,0,0,5,8,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92857 : Forces 13 101 10 [2,1,0,7,9,0,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step237730 : Forces 13 101 12 [2,1,0,7,0,9,0,5,8,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237731 : Forces 13 101 12 [2,1,11,7,0,9,0,5,8,0,6,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step237732 : Forces 13 101 12 [2,1,0,7,11,9,0,5,8,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step237733 : Forces 13 101 12 [2,1,0,7,0,9,11,5,8,0,6,4] [] Required := by
  refine priced 10003 [(85,p 0x64c52462902d4726414834618830c2),(770,p 0x64c524629029472239482c518828c2),(342,p 0x1929491a294824418820c2)] ?_
  decide +kernel

theorem step237734 : Forces 13 101 12 [2,1,0,7,0,9,0,5,8,11,6,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step155938 : Forces 13 101 11 [2,1,0,7,0,9,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step237730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237731⟩, True.intro⟩, step237732⟩, True.intro⟩, step237733⟩, True.intro⟩, True.intro⟩, step237734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92858 : Forces 13 101 10 [2,1,0,7,0,9,0,5,8,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155938
  decide +kernel

theorem step92859 : Forces 13 101 10 [2,1,0,7,0,0,9,5,8,0,6,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step92860 : Forces 13 101 10 [2,1,0,7,0,0,0,5,8,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step45037 : Forces 13 101 9 [2,1,0,7,0,0,0,5,8,0,6,4] [] Required := by
  refine splitGap ?_ step92855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92856⟩, True.intro⟩, step92857⟩, step92858⟩, step92859⟩, True.intro⟩, True.intro⟩, step92860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92861 : Forces 13 101 10 [2,1,0,7,0,0,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step92862 : Forces 13 101 10 [2,1,9,7,0,0,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237735 : Forces 13 101 12 [2,1,0,7,9,0,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step237736 : Forces 13 101 12 [2,1,11,7,9,0,0,5,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step333158 : Forces 13 101 13 [2,1,0,7,9,11,0,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step333159 : Forces 13 101 13 [2,1,12,7,9,11,0,5,0,8,6,4] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step395911 : Forces 13 101 14 [2,1,0,7,9,11,12,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395912 : Forces 13 101 14 [2,1,13,7,9,11,12,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395913 : Forces 13 101 14 [2,1,0,7,9,11,12,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333160 : Forces 13 101 13 [2,1,0,7,9,11,12,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333161 : Forces 13 101 13 [2,1,0,7,9,11,0,5,12,8,6,4] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step237737 : Forces 13 101 12 [2,1,0,7,9,11,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step333158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333160⟩, True.intro⟩, step333161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237738 : Forces 13 101 12 [2,1,0,7,9,0,11,5,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237739 : Forces 13 101 12 [2,1,0,7,9,0,0,5,11,8,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step155939 : Forces 13 101 11 [2,1,0,7,9,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237736⟩, True.intro⟩, True.intro⟩, step237737⟩, step237738⟩, True.intro⟩, step237739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92863 : Forces 13 101 10 [2,1,0,7,9,0,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155939
  decide +kernel

theorem step237740 : Forces 13 101 12 [2,1,0,7,0,9,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237741 : Forces 13 101 12 [2,1,11,7,0,9,0,5,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step237742 : Forces 13 101 12 [2,1,0,7,11,9,0,5,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step333162 : Forces 13 101 13 [2,1,0,7,0,9,11,5,0,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step333163 : Forces 13 101 13 [2,1,12,7,0,9,11,5,0,8,6,4] [] Required := by
  refine collision 1 4 5 7 20 ?_
  decide +kernel

theorem step395914 : Forces 13 101 14 [2,1,0,7,12,9,11,5,0,8,6,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395915 : Forces 13 101 14 [2,1,13,7,12,9,11,5,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step395916 : Forces 13 101 14 [2,1,0,7,12,9,11,5,13,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step333164 : Forces 13 101 13 [2,1,0,7,12,9,11,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step395914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333165 : Forces 13 101 13 [2,1,0,7,0,9,11,5,12,8,6,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step237743 : Forces 13 101 12 [2,1,0,7,0,9,11,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step333162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333163⟩, True.intro⟩, step333164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237744 : Forces 13 101 12 [2,1,0,7,0,9,0,5,11,8,6,4] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step155940 : Forces 13 101 11 [2,1,0,7,0,9,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237741⟩, True.intro⟩, step237742⟩, True.intro⟩, step237743⟩, True.intro⟩, step237744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92864 : Forces 13 101 10 [2,1,0,7,0,9,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155940
  decide +kernel

theorem step92865 : Forces 13 101 10 [2,1,0,7,0,0,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92866 : Forces 13 101 10 [2,1,0,7,0,0,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45038 : Forces 13 101 9 [2,1,0,7,0,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step92861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92862⟩, True.intro⟩, step92863⟩, step92864⟩, step92865⟩, True.intro⟩, step92866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19946 : Forces 13 101 8 [2,1,0,7,0,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step45032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45033⟩, True.intro⟩, step45034⟩, step45035⟩, step45036⟩, True.intro⟩, step45037⟩, step45038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45039 : Forces 13 101 9 [2,1,0,0,7,0,0,5,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45040 : Forces 13 101 9 [2,1,8,0,7,0,0,5,0,0,6,4] [] Required := by
  refine priced 9999 [(444,p 0x32c98941344731468a41852082902),(667,p 0x32a92941344731468a41852082902),(3333,p 0x1525291e318c)] ?_
  decide +kernel

theorem step92867 : Forces 13 101 10 [2,1,0,8,7,0,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step92868 : Forces 13 101 10 [2,1,9,8,7,0,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92869 : Forces 13 101 10 [2,1,0,8,7,9,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92870 : Forces 13 101 10 [2,1,0,8,7,0,9,5,0,0,6,4] [] Required := by
  refine priced 10003 [(263,p 0x1964c4a0524e4c8314418834618828c2),(263,p 0x1964c4a0524e4c831441882c518828c2),(527,p 0x1964b4a04a4e44831439882c518828c2),(526,p 0x5294)] ?_
  decide +kernel

theorem step92871 : Forces 13 101 10 [2,1,0,8,7,0,0,5,9,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step92872 : Forces 13 101 10 [2,1,0,8,7,0,0,5,0,9,6,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step45041 : Forces 13 101 9 [2,1,0,8,7,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92868⟩, True.intro⟩, True.intro⟩, step92869⟩, step92870⟩, True.intro⟩, step92871⟩, step92872⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92873 : Forces 13 101 10 [2,1,0,0,7,8,0,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step92874 : Forces 13 101 10 [2,1,9,0,7,8,0,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92875 : Forces 13 101 10 [2,1,0,9,7,8,0,5,0,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x1964c4a0b94730939441c834618830c2),(555,p 0x1964c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step92876 : Forces 13 101 10 [2,1,0,0,7,8,9,5,0,0,6,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237745 : Forces 13 101 12 [2,1,0,0,7,8,0,5,9,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237746 : Forces 13 101 12 [2,1,11,0,7,8,0,5,9,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237747 : Forces 13 101 12 [2,1,0,11,7,8,0,5,9,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237748 : Forces 13 101 12 [2,1,0,0,7,8,11,5,9,0,6,4] [] Required := by
  refine priced 10003 [(370,p 0x326292314814a38f34618828c2),(618,p 0x326292314814a38d2c518828c2),(123,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step237749 : Forces 13 101 12 [2,1,0,0,7,8,0,5,9,11,6,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step155941 : Forces 13 101 11 [2,1,0,0,7,8,0,5,9,0,6,4] [] Required := by
  refine splitGap ?_ step237745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237746⟩, step237747⟩, True.intro⟩, True.intro⟩, step237748⟩, True.intro⟩, True.intro⟩, step237749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92877 : Forces 13 101 10 [2,1,0,0,7,8,0,5,9,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155941
  decide +kernel

theorem step92878 : Forces 13 101 10 [2,1,0,0,7,8,0,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step45042 : Forces 13 101 9 [2,1,0,0,7,8,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92874⟩, step92875⟩, True.intro⟩, True.intro⟩, step92876⟩, True.intro⟩, step92877⟩, step92878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92879 : Forces 13 101 10 [2,1,0,0,7,0,8,5,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92880 : Forces 13 101 10 [2,1,9,0,7,0,8,5,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237750 : Forces 13 101 12 [2,1,0,9,7,0,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step237751 : Forces 13 101 12 [2,1,11,9,7,0,8,5,0,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step237752 : Forces 13 101 12 [2,1,0,9,7,11,8,5,0,0,6,4] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step237753 : Forces 13 101 12 [2,1,0,9,7,0,8,5,11,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step333166 : Forces 13 101 13 [2,1,0,9,7,0,8,5,0,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333167 : Forces 13 101 13 [2,1,12,9,7,0,8,5,0,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step429066 : Forces 13 101 15 [2,1,0,9,7,12,8,5,0,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429067 : Forces 13 101 15 [2,1,14,9,7,12,8,5,0,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429068 : Forces 13 101 15 [2,1,0,9,7,12,8,5,14,11,6,4] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step395917 : Forces 13 101 14 [2,1,0,9,7,12,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step429066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333168 : Forces 13 101 13 [2,1,0,9,7,12,8,5,0,11,6,4] [] Required := by
  refine advance 6 8 ?_ step395917
  decide +kernel

theorem step333169 : Forces 13 101 13 [2,1,0,9,7,0,8,5,12,11,6,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step237754 : Forces 13 101 12 [2,1,0,9,7,0,8,5,0,11,6,4] [] Required := by
  refine splitGap ?_ step333166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333167⟩, True.intro⟩, True.intro⟩, step333168⟩, True.intro⟩, True.intro⟩, step333169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155942 : Forces 13 101 11 [2,1,0,9,7,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237751⟩, True.intro⟩, True.intro⟩, step237752⟩, True.intro⟩, True.intro⟩, step237753⟩, step237754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92881 : Forces 13 101 10 [2,1,0,9,7,0,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155942
  decide +kernel

theorem step237755 : Forces 13 101 12 [2,1,0,0,7,9,8,5,0,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step237756 : Forces 13 101 12 [2,1,11,0,7,9,8,5,0,0,6,4] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step237757 : Forces 13 101 12 [2,1,0,11,7,9,8,5,0,0,6,4] [] Required := by
  refine priced 10003 [(667,p 0x65931281693894984a4a34618830c2),(666,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step237758 : Forces 13 101 12 [2,1,0,0,7,9,8,5,11,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237759 : Forces 13 101 12 [2,1,0,0,7,9,8,5,0,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155943 : Forces 13 101 11 [2,1,0,0,7,9,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step237755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237756⟩, step237757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237758⟩, step237759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92882 : Forces 13 101 10 [2,1,0,0,7,9,8,5,0,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155943
  decide +kernel

theorem step92883 : Forces 13 101 10 [2,1,0,0,7,0,8,5,9,0,6,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step237760 : Forces 13 101 12 [2,1,0,0,7,0,8,5,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step237761 : Forces 13 101 12 [2,1,11,0,7,0,8,5,0,9,6,4] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step333170 : Forces 13 101 13 [2,1,0,11,7,0,8,5,0,9,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step333171 : Forces 13 101 13 [2,1,12,11,7,0,8,5,0,9,6,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step333172 : Forces 13 101 13 [2,1,0,11,7,12,8,5,0,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step333173 : Forces 13 101 13 [2,1,0,11,7,0,8,5,12,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237762 : Forces 13 101 12 [2,1,0,11,7,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step333170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333171⟩, True.intro⟩, True.intro⟩, step333172⟩, True.intro⟩, True.intro⟩, step333173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237763 : Forces 13 101 12 [2,1,0,0,7,11,8,5,0,9,6,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step237764 : Forces 13 101 12 [2,1,0,0,7,0,8,5,11,9,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step155944 : Forces 13 101 11 [2,1,0,0,7,0,8,5,0,9,6,4] [] Required := by
  refine splitGap ?_ step237760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237761⟩, step237762⟩, True.intro⟩, step237763⟩, True.intro⟩, True.intro⟩, step237764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92884 : Forces 13 101 10 [2,1,0,0,7,0,8,5,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step155944
  decide +kernel

theorem step45043 : Forces 13 101 9 [2,1,0,0,7,0,8,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step92879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92880⟩, step92881⟩, True.intro⟩, step92882⟩, True.intro⟩, True.intro⟩, step92883⟩, step92884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45044 : Forces 13 101 9 [2,1,0,0,7,0,0,5,8,0,6,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step92885 : Forces 13 101 10 [2,1,0,0,7,0,0,5,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step92886 : Forces 13 101 10 [2,1,9,0,7,0,0,5,0,8,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237765 : Forces 13 101 12 [2,1,0,9,7,0,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step237766 : Forces 13 101 12 [2,1,11,9,7,0,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237767 : Forces 13 101 12 [2,1,0,9,7,11,0,5,0,8,6,4] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step237768 : Forces 13 101 12 [2,1,0,9,7,0,11,5,0,8,6,4] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step237769 : Forces 13 101 12 [2,1,0,9,7,0,0,5,11,8,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step155945 : Forces 13 101 11 [2,1,0,9,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237766⟩, True.intro⟩, True.intro⟩, step237767⟩, step237768⟩, True.intro⟩, step237769⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92887 : Forces 13 101 10 [2,1,0,9,7,0,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155945
  decide +kernel

theorem step237770 : Forces 13 101 12 [2,1,0,0,7,9,0,5,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237771 : Forces 13 101 12 [2,1,11,0,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step237772 : Forces 13 101 12 [2,1,0,11,7,9,0,5,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step237773 : Forces 13 101 12 [2,1,0,0,7,9,11,5,0,8,6,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step237774 : Forces 13 101 12 [2,1,0,0,7,9,0,5,11,8,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step155946 : Forces 13 101 11 [2,1,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step237770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237771⟩, step237772⟩, True.intro⟩, True.intro⟩, step237773⟩, True.intro⟩, step237774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92888 : Forces 13 101 10 [2,1,0,0,7,9,0,5,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step155946
  decide +kernel

theorem step92889 : Forces 13 101 10 [2,1,0,0,7,0,9,5,0,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step92890 : Forces 13 101 10 [2,1,0,0,7,0,0,5,9,8,6,4] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step45045 : Forces 13 101 9 [2,1,0,0,7,0,0,5,0,8,6,4] [] Required := by
  refine splitGap ?_ step92885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92886⟩, step92887⟩, True.intro⟩, step92888⟩, step92889⟩, True.intro⟩, step92890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19947 : Forces 13 101 8 [2,1,0,0,7,0,0,5,0,0,6,4] [] Required := by
  refine splitGap ?_ step45039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45040⟩, step45041⟩, True.intro⟩, step45042⟩, step45043⟩, True.intro⟩, step45044⟩, step45045⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

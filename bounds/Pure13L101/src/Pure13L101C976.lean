import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33536 : Forces 13 101 9 [1,3,0,0,0,0,6,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step72180 : Forces 13 101 10 [1,3,8,0,0,0,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step72181 : Forces 13 101 10 [1,3,8,9,0,0,6,7,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464a4a0524e4cf18a40a51852882942),(238,p 0x64c5a8a94940949c89a2948),(1191,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step130845 : Forces 13 101 11 [1,3,8,0,9,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step130846 : Forces 13 101 11 [1,3,8,10,9,0,6,7,0,5,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step416474 : Forces 13 101 15 [1,3,8,0,9,10,6,7,0,5,0,2] [14] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step416475 : Forces 13 101 15 [1,3,8,14,9,10,6,7,0,5,0,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step416476 : Forces 13 101 15 [1,3,8,0,9,10,6,7,14,5,0,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step416477 : Forces 13 101 15 [1,3,8,0,9,10,6,7,0,5,14,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step373896 : Forces 13 101 14 [1,3,8,0,9,10,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step416474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step416475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416476⟩, True.intro⟩, step416477⟩, True.intro⟩
  decide +kernel

theorem step296652 : Forces 13 101 13 [1,3,8,0,9,10,6,7,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step373896
  decide +kernel

theorem step205729 : Forces 13 101 12 [1,3,8,0,9,10,6,7,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step296652
  decide +kernel

theorem step130847 : Forces 13 101 11 [1,3,8,0,9,10,6,7,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step205729
  decide +kernel

theorem step130848 : Forces 13 101 11 [1,3,8,0,9,0,6,7,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step130849 : Forces 13 101 11 [1,3,8,0,9,0,6,7,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step72182 : Forces 13 101 10 [1,3,8,0,9,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step130846⟩, True.intro⟩, step130847⟩, True.intro⟩, True.intro⟩, step130848⟩, True.intro⟩, step130849⟩, True.intro⟩
  decide +kernel

theorem step72183 : Forces 13 101 10 [1,3,8,0,0,9,6,7,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a2a525025272258841842082102),(2,p 0xc98b51529281e58841842082102),(1,p 0xc98b51525281e2108)] ?_
  decide +kernel

theorem step72184 : Forces 13 101 10 [1,3,8,0,0,0,6,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step72185 : Forces 13 101 10 [1,3,8,0,0,0,6,7,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step33537 : Forces 13 101 9 [1,3,8,0,0,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72181⟩, step72182⟩, step72183⟩, True.intro⟩, True.intro⟩, step72184⟩, True.intro⟩, step72185⟩, True.intro⟩
  decide +kernel

theorem step72186 : Forces 13 101 10 [1,3,0,8,0,0,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step72187 : Forces 13 101 10 [1,3,9,8,0,0,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step130850 : Forces 13 101 11 [1,3,0,8,9,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130851 : Forces 13 101 11 [1,3,10,8,9,0,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205730 : Forces 13 101 12 [1,3,0,8,9,10,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205731 : Forces 13 101 12 [1,3,11,8,9,10,6,7,0,5,0,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step205732 : Forces 13 101 12 [1,3,0,8,9,10,6,7,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205733 : Forces 13 101 12 [1,3,0,8,9,10,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130852 : Forces 13 101 11 [1,3,0,8,9,10,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205732⟩, True.intro⟩, step205733⟩, True.intro⟩
  decide +kernel

theorem step130853 : Forces 13 101 11 [1,3,0,8,9,0,6,7,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130854 : Forces 13 101 11 [1,3,0,8,9,0,6,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72188 : Forces 13 101 10 [1,3,0,8,9,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130851⟩, True.intro⟩, True.intro⟩, step130852⟩, True.intro⟩, True.intro⟩, step130853⟩, True.intro⟩, step130854⟩, True.intro⟩
  decide +kernel

theorem step130855 : Forces 13 101 11 [1,3,0,8,0,9,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130856 : Forces 13 101 11 [1,3,10,8,0,9,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205734 : Forces 13 101 12 [1,3,0,8,10,9,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205735 : Forces 13 101 12 [1,3,11,8,10,9,6,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step205736 : Forces 13 101 12 [1,3,0,8,10,9,6,7,11,5,0,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step205737 : Forces 13 101 12 [1,3,0,8,10,9,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130857 : Forces 13 101 11 [1,3,0,8,10,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205736⟩, True.intro⟩, step205737⟩, True.intro⟩
  decide +kernel

theorem step130858 : Forces 13 101 11 [1,3,0,8,0,9,6,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130859 : Forces 13 101 11 [1,3,0,8,0,9,6,7,0,5,10,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step72189 : Forces 13 101 10 [1,3,0,8,0,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130856⟩, True.intro⟩, step130857⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130858⟩, True.intro⟩, step130859⟩, True.intro⟩
  decide +kernel

theorem step72190 : Forces 13 101 10 [1,3,0,8,0,0,6,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130860 : Forces 13 101 11 [1,3,0,8,0,0,6,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step130861 : Forces 13 101 11 [1,3,10,8,0,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296653 : Forces 13 101 13 [1,3,0,8,10,0,6,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296654 : Forces 13 101 13 [1,3,12,8,10,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296655 : Forces 13 101 13 [1,3,0,8,10,12,6,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296656 : Forces 13 101 13 [1,3,0,8,10,0,6,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205738 : Forces 13 101 12 [1,3,0,8,10,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step296653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296654⟩, True.intro⟩, True.intro⟩, step296655⟩, True.intro⟩, True.intro⟩, step296656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130862 : Forces 13 101 11 [1,3,0,8,10,0,6,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205738
  decide +kernel

theorem step130863 : Forces 13 101 11 [1,3,0,8,0,10,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130864 : Forces 13 101 11 [1,3,0,8,0,0,6,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step72191 : Forces 13 101 10 [1,3,0,8,0,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130861⟩, True.intro⟩, step130862⟩, step130863⟩, True.intro⟩, True.intro⟩, step130864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33538 : Forces 13 101 9 [1,3,0,8,0,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72187⟩, True.intro⟩, step72188⟩, step72189⟩, True.intro⟩, True.intro⟩, step72190⟩, True.intro⟩, step72191⟩, True.intro⟩
  decide +kernel

theorem step72192 : Forces 13 101 10 [1,3,0,0,8,0,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step72193 : Forces 13 101 10 [1,3,9,0,8,0,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step130865 : Forces 13 101 11 [1,3,0,9,8,0,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step130866 : Forces 13 101 11 [1,3,10,9,8,0,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205739 : Forces 13 101 12 [1,3,0,9,8,10,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205740 : Forces 13 101 12 [1,3,11,9,8,10,6,7,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step205741 : Forces 13 101 12 [1,3,0,9,8,10,6,7,11,5,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step205742 : Forces 13 101 12 [1,3,0,9,8,10,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130867 : Forces 13 101 11 [1,3,0,9,8,10,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205741⟩, True.intro⟩, step205742⟩, True.intro⟩
  decide +kernel

theorem step130868 : Forces 13 101 11 [1,3,0,9,8,0,6,7,10,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130869 : Forces 13 101 11 [1,3,0,9,8,0,6,7,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step72194 : Forces 13 101 10 [1,3,0,9,8,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130866⟩, True.intro⟩, True.intro⟩, step130867⟩, True.intro⟩, True.intro⟩, step130868⟩, True.intro⟩, step130869⟩, True.intro⟩
  decide +kernel

theorem step130870 : Forces 13 101 11 [1,3,0,0,8,9,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130871 : Forces 13 101 11 [1,3,10,0,8,9,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205743 : Forces 13 101 12 [1,3,0,10,8,9,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205744 : Forces 13 101 12 [1,3,11,10,8,9,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205745 : Forces 13 101 12 [1,3,0,10,8,9,6,7,11,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205746 : Forces 13 101 12 [1,3,0,10,8,9,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130872 : Forces 13 101 11 [1,3,0,10,8,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205745⟩, True.intro⟩, step205746⟩, True.intro⟩
  decide +kernel

theorem step130873 : Forces 13 101 11 [1,3,0,0,8,9,6,7,10,5,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step130874 : Forces 13 101 11 [1,3,0,0,8,9,6,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72195 : Forces 13 101 10 [1,3,0,0,8,9,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130871⟩, step130872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130873⟩, True.intro⟩, step130874⟩, True.intro⟩
  decide +kernel

theorem step72196 : Forces 13 101 10 [1,3,0,0,8,0,6,7,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130875 : Forces 13 101 11 [1,3,0,0,8,0,6,7,0,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step130876 : Forces 13 101 11 [1,3,10,0,8,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step296657 : Forces 13 101 13 [1,3,0,10,8,0,6,7,0,5,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step296658 : Forces 13 101 13 [1,3,12,10,8,0,6,7,0,5,9,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step296659 : Forces 13 101 13 [1,3,0,10,8,12,6,7,0,5,9,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step296660 : Forces 13 101 13 [1,3,0,10,8,0,6,7,12,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step205747 : Forces 13 101 12 [1,3,0,10,8,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step296657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296658⟩, True.intro⟩, True.intro⟩, step296659⟩, True.intro⟩, True.intro⟩, step296660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130877 : Forces 13 101 11 [1,3,0,10,8,0,6,7,0,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205747
  decide +kernel

theorem step130878 : Forces 13 101 11 [1,3,0,0,8,10,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130879 : Forces 13 101 11 [1,3,0,0,8,0,6,7,10,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step72197 : Forces 13 101 10 [1,3,0,0,8,0,6,7,0,5,9,2] [] Required := by
  refine splitGap ?_ step130875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130876⟩, step130877⟩, True.intro⟩, step130878⟩, True.intro⟩, True.intro⟩, step130879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33539 : Forces 13 101 9 [1,3,0,0,8,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72193⟩, step72194⟩, True.intro⟩, step72195⟩, True.intro⟩, True.intro⟩, step72196⟩, True.intro⟩, step72197⟩, True.intro⟩
  decide +kernel

theorem step72198 : Forces 13 101 10 [1,3,0,0,0,8,6,7,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step72199 : Forces 13 101 10 [1,3,9,0,0,8,6,7,0,5,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step130880 : Forces 13 101 11 [1,3,0,9,0,8,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step130881 : Forces 13 101 11 [1,3,10,9,0,8,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205748 : Forces 13 101 12 [1,3,0,9,10,8,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205749 : Forces 13 101 12 [1,3,11,9,10,8,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step205750 : Forces 13 101 12 [1,3,0,9,10,8,6,7,11,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step205751 : Forces 13 101 12 [1,3,0,9,10,8,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130882 : Forces 13 101 11 [1,3,0,9,10,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205750⟩, True.intro⟩, step205751⟩, True.intro⟩
  decide +kernel

theorem step130883 : Forces 13 101 11 [1,3,0,9,0,8,6,7,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step205752 : Forces 13 101 12 [1,3,0,9,0,8,6,7,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step205753 : Forces 13 101 12 [1,3,11,9,0,8,6,7,0,5,10,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step446188 : Forces 13 101 17 [1,3,0,9,11,8,6,7,0,5,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446189 : Forces 13 101 17 [1,3,16,9,11,8,6,7,0,5,10,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step446190 : Forces 13 101 17 [1,3,0,9,11,8,6,7,16,5,10,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step437397 : Forces 13 101 16 [1,3,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step446188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416478 : Forces 13 101 15 [1,3,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 9 11 ?_ step437397
  decide +kernel

theorem step373897 : Forces 13 101 14 [1,3,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 5 7 ?_ step416478
  decide +kernel

theorem step296661 : Forces 13 101 13 [1,3,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 6 8 ?_ step373897
  decide +kernel

theorem step205754 : Forces 13 101 12 [1,3,0,9,11,8,6,7,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step296661
  decide +kernel

theorem step205755 : Forces 13 101 12 [1,3,0,9,0,8,6,7,11,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step130884 : Forces 13 101 11 [1,3,0,9,0,8,6,7,0,5,10,2] [] Required := by
  refine splitGap ?_ step205752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205753⟩, True.intro⟩, step205754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72200 : Forces 13 101 10 [1,3,0,9,0,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130881⟩, True.intro⟩, step130882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130883⟩, True.intro⟩, step130884⟩, True.intro⟩
  decide +kernel

theorem step130885 : Forces 13 101 11 [1,3,0,0,9,8,6,7,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step130886 : Forces 13 101 11 [1,3,10,0,9,8,6,7,0,5,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step205756 : Forces 13 101 12 [1,3,0,10,9,8,6,7,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step205757 : Forces 13 101 12 [1,3,11,10,9,8,6,7,0,5,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step205758 : Forces 13 101 12 [1,3,0,10,9,8,6,7,11,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205759 : Forces 13 101 12 [1,3,0,10,9,8,6,7,0,5,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step130887 : Forces 13 101 11 [1,3,0,10,9,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step205756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205758⟩, True.intro⟩, step205759⟩, True.intro⟩
  decide +kernel

theorem step130888 : Forces 13 101 11 [1,3,0,0,9,8,6,7,10,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130889 : Forces 13 101 11 [1,3,0,0,9,8,6,7,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step72201 : Forces 13 101 10 [1,3,0,0,9,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step130885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130886⟩, step130887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130888⟩, True.intro⟩, step130889⟩, True.intro⟩
  decide +kernel

theorem step72202 : Forces 13 101 10 [1,3,0,0,0,8,6,7,9,5,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step72203 : Forces 13 101 10 [1,3,0,0,0,8,6,7,0,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33540 : Forces 13 101 9 [1,3,0,0,0,8,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step72198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72199⟩, step72200⟩, step72201⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72202⟩, True.intro⟩, step72203⟩, True.intro⟩
  decide +kernel

theorem step33541 : Forces 13 101 9 [1,3,0,0,0,0,6,7,8,5,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step33542 : Forces 13 101 9 [1,3,0,0,0,0,6,7,0,5,8,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step14736 : Forces 13 101 8 [1,3,0,0,0,0,6,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step33536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33537⟩, step33538⟩, step33539⟩, step33540⟩, True.intro⟩, True.intro⟩, step33541⟩, True.intro⟩, step33542⟩, True.intro⟩
  decide +kernel

theorem step33543 : Forces 13 101 9 [1,3,0,0,0,0,6,0,7,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c92839344f2c518828c2),(1,p 0xc98b50c5a499283913cd24418820c2),(1,p 0x64c5a8990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33544 : Forces 13 101 9 [1,3,8,0,0,0,6,0,7,5,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step72204 : Forces 13 101 10 [1,3,0,8,0,0,6,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c9a239482c518828c2),(1,p 0x64c5a862d24c941c89e314824418820c2),(1,p 0x3262d44c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72205 : Forces 13 101 10 [1,3,9,8,0,0,6,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130890 : Forces 13 101 11 [1,3,0,8,9,0,6,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130891 : Forces 13 101 11 [1,3,10,8,9,0,6,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step205760 : Forces 13 101 12 [1,3,0,8,9,10,6,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205761 : Forces 13 101 12 [1,3,11,8,9,10,6,0,7,5,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step205762 : Forces 13 101 12 [1,3,0,8,9,10,6,11,7,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step205763 : Forces 13 101 12 [1,3,0,8,9,10,6,0,7,5,11,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step130892 : Forces 13 101 11 [1,3,0,8,9,10,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205762⟩, True.intro⟩, True.intro⟩, step205763⟩, True.intro⟩
  decide +kernel

theorem step130893 : Forces 13 101 11 [1,3,0,8,9,0,6,10,7,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130894 : Forces 13 101 11 [1,3,0,8,9,0,6,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72206 : Forces 13 101 10 [1,3,0,8,9,0,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130891⟩, True.intro⟩, True.intro⟩, step130892⟩, True.intro⟩, step130893⟩, True.intro⟩, True.intro⟩, step130894⟩, True.intro⟩
  decide +kernel

theorem step72207 : Forces 13 101 10 [1,3,0,8,0,9,6,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step72208 : Forces 13 101 10 [1,3,0,8,0,0,6,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step130895 : Forces 13 101 11 [1,3,0,8,0,0,6,0,7,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step130896 : Forces 13 101 11 [1,3,10,8,0,0,6,0,7,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step373898 : Forces 13 101 14 [1,3,0,8,10,0,6,0,7,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373899 : Forces 13 101 14 [1,3,13,8,10,0,6,0,7,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step373900 : Forces 13 101 14 [1,3,0,8,10,13,6,0,7,5,9,2] [] Required := by
  refine collision 4 6 8 12 23 ?_
  decide +kernel

theorem step373901 : Forces 13 101 14 [1,3,0,8,10,0,6,13,7,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step296662 : Forces 13 101 13 [1,3,0,8,10,0,6,0,7,5,9,2] [] Required := by
  refine splitGap ?_ step373898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373899⟩, True.intro⟩, True.intro⟩, step373900⟩, True.intro⟩, step373901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205764 : Forces 13 101 12 [1,3,0,8,10,0,6,0,7,5,9,2] [] Required := by
  refine advance 8 10 ?_ step296662
  decide +kernel

theorem step130897 : Forces 13 101 11 [1,3,0,8,10,0,6,0,7,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205764
  decide +kernel

theorem step130898 : Forces 13 101 11 [1,3,0,8,0,10,6,0,7,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130899 : Forces 13 101 11 [1,3,0,8,0,0,6,10,7,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step72209 : Forces 13 101 10 [1,3,0,8,0,0,6,0,7,5,9,2] [] Required := by
  refine splitGap ?_ step130895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130896⟩, True.intro⟩, step130897⟩, step130898⟩, True.intro⟩, step130899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33545 : Forces 13 101 9 [1,3,0,8,0,0,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72205⟩, True.intro⟩, step72206⟩, step72207⟩, True.intro⟩, step72208⟩, True.intro⟩, True.intro⟩, step72209⟩, True.intro⟩
  decide +kernel

theorem step72210 : Forces 13 101 10 [1,3,0,0,8,0,6,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72211 : Forces 13 101 10 [1,3,9,0,8,0,6,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step130900 : Forces 13 101 11 [1,3,0,9,8,0,6,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step130901 : Forces 13 101 11 [1,3,10,9,8,0,6,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step205765 : Forces 13 101 12 [1,3,0,9,8,10,6,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205766 : Forces 13 101 12 [1,3,11,9,8,10,6,0,7,5,0,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step205767 : Forces 13 101 12 [1,3,0,9,8,10,6,11,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step205768 : Forces 13 101 12 [1,3,0,9,8,10,6,0,7,5,11,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step130902 : Forces 13 101 11 [1,3,0,9,8,10,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205767⟩, True.intro⟩, True.intro⟩, step205768⟩, True.intro⟩
  decide +kernel

theorem step130903 : Forces 13 101 11 [1,3,0,9,8,0,6,10,7,5,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step130904 : Forces 13 101 11 [1,3,0,9,8,0,6,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72212 : Forces 13 101 10 [1,3,0,9,8,0,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130901⟩, True.intro⟩, True.intro⟩, step130902⟩, True.intro⟩, step130903⟩, True.intro⟩, True.intro⟩, step130904⟩, True.intro⟩
  decide +kernel

theorem step130905 : Forces 13 101 11 [1,3,0,0,8,9,6,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step205769 : Forces 13 101 12 [1,3,10,0,8,9,6,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step205770 : Forces 13 101 12 [1,3,10,11,8,9,6,0,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step205771 : Forces 13 101 12 [1,3,10,0,8,9,6,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205772 : Forces 13 101 12 [1,3,10,0,8,9,6,0,7,5,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130906 : Forces 13 101 11 [1,3,10,0,8,9,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step205770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205771⟩, True.intro⟩, True.intro⟩, step205772⟩, True.intro⟩
  decide +kernel

theorem step205773 : Forces 13 101 12 [1,3,0,10,8,9,6,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205774 : Forces 13 101 12 [1,3,11,10,8,9,6,0,7,5,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step205775 : Forces 13 101 12 [1,3,0,10,8,9,6,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205776 : Forces 13 101 12 [1,3,0,10,8,9,6,0,7,5,11,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step130907 : Forces 13 101 11 [1,3,0,10,8,9,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205775⟩, True.intro⟩, True.intro⟩, step205776⟩, True.intro⟩
  decide +kernel

theorem step130908 : Forces 13 101 11 [1,3,0,0,8,9,6,10,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130909 : Forces 13 101 11 [1,3,0,0,8,9,6,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72213 : Forces 13 101 10 [1,3,0,0,8,9,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130906⟩, step130907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130908⟩, True.intro⟩, True.intro⟩, step130909⟩, True.intro⟩
  decide +kernel

theorem step72214 : Forces 13 101 10 [1,3,0,0,8,0,6,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step130910 : Forces 13 101 11 [1,3,0,0,8,0,6,0,7,5,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step130911 : Forces 13 101 11 [1,3,10,0,8,0,6,0,7,5,9,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step373902 : Forces 13 101 14 [1,3,0,10,8,0,6,0,7,5,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step373903 : Forces 13 101 14 [1,3,13,10,8,0,6,0,7,5,9,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step373904 : Forces 13 101 14 [1,3,0,10,8,13,6,0,7,5,9,2] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step373905 : Forces 13 101 14 [1,3,0,10,8,0,6,13,7,5,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step296663 : Forces 13 101 13 [1,3,0,10,8,0,6,0,7,5,9,2] [] Required := by
  refine splitGap ?_ step373902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step373903⟩, True.intro⟩, True.intro⟩, step373904⟩, True.intro⟩, step373905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step205777 : Forces 13 101 12 [1,3,0,10,8,0,6,0,7,5,9,2] [] Required := by
  refine advance 8 10 ?_ step296663
  decide +kernel

theorem step130912 : Forces 13 101 11 [1,3,0,10,8,0,6,0,7,5,9,2] [] Required := by
  refine advance 10 12 ?_ step205777
  decide +kernel

theorem step130913 : Forces 13 101 11 [1,3,0,0,8,10,6,0,7,5,9,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step130914 : Forces 13 101 11 [1,3,0,0,8,0,6,10,7,5,9,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step72215 : Forces 13 101 10 [1,3,0,0,8,0,6,0,7,5,9,2] [] Required := by
  refine splitGap ?_ step130910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130911⟩, step130912⟩, True.intro⟩, step130913⟩, True.intro⟩, step130914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33546 : Forces 13 101 9 [1,3,0,0,8,0,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72211⟩, step72212⟩, True.intro⟩, step72213⟩, True.intro⟩, step72214⟩, True.intro⟩, True.intro⟩, step72215⟩, True.intro⟩
  decide +kernel

theorem step72216 : Forces 13 101 10 [1,3,0,0,0,8,6,0,7,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step72217 : Forces 13 101 10 [1,3,9,0,0,8,6,0,7,5,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step72218 : Forces 13 101 10 [1,3,0,9,0,8,6,0,7,5,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step130915 : Forces 13 101 11 [1,3,0,0,9,8,6,0,7,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step130916 : Forces 13 101 11 [1,3,10,0,9,8,6,0,7,5,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step205778 : Forces 13 101 12 [1,3,0,10,9,8,6,0,7,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step205779 : Forces 13 101 12 [1,3,11,10,9,8,6,0,7,5,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step205780 : Forces 13 101 12 [1,3,0,10,9,8,6,11,7,5,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step205781 : Forces 13 101 12 [1,3,0,10,9,8,6,0,7,5,11,2] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step130917 : Forces 13 101 11 [1,3,0,10,9,8,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step205778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step205779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step205780⟩, True.intro⟩, True.intro⟩, step205781⟩, True.intro⟩
  decide +kernel

theorem step130918 : Forces 13 101 11 [1,3,0,0,9,8,6,10,7,5,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step130919 : Forces 13 101 11 [1,3,0,0,9,8,6,0,7,5,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step72219 : Forces 13 101 10 [1,3,0,0,9,8,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step130915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130916⟩, step130917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130918⟩, True.intro⟩, True.intro⟩, step130919⟩, True.intro⟩
  decide +kernel

theorem step72220 : Forces 13 101 10 [1,3,0,0,0,8,6,9,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step72221 : Forces 13 101 10 [1,3,0,0,0,8,6,0,7,5,9,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step33547 : Forces 13 101 9 [1,3,0,0,0,8,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step72216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72217⟩, step72218⟩, step72219⟩, True.intro⟩, True.intro⟩, step72220⟩, True.intro⟩, True.intro⟩, step72221⟩, True.intro⟩
  decide +kernel

theorem step33548 : Forces 13 101 9 [1,3,0,0,0,0,6,8,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step33549 : Forces 13 101 9 [1,3,0,0,0,0,6,0,7,5,8,2] [] Required := by
  refine priced 5 [(1,p 0xa92838f3cb24418818c2),(1,p 0x6962108)] ?_
  decide +kernel

theorem step14737 : Forces 13 101 8 [1,3,0,0,0,0,6,0,7,5,0,2] [] Required := by
  refine splitGap ?_ step33543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33544⟩, step33545⟩, step33546⟩, step33547⟩, True.intro⟩, step33548⟩, True.intro⟩, True.intro⟩, step33549⟩, True.intro⟩
  decide +kernel

end Pure13L101

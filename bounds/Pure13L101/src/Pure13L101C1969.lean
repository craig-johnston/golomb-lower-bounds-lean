import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step96177 : Forces 13 101 10 [3,1,0,0,0,0,7,5,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step96178 : Forces 13 101 10 [3,1,9,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step160945 : Forces 13 101 11 [3,1,0,9,0,0,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step160946 : Forces 13 101 11 [3,1,10,9,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step245638 : Forces 13 101 12 [3,1,0,9,10,0,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245639 : Forces 13 101 12 [3,1,11,9,10,0,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400137 : Forces 13 101 14 [3,1,0,9,10,11,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step400138 : Forces 13 101 14 [3,1,13,9,10,11,7,5,0,0,6,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step400139 : Forces 13 101 14 [3,1,0,9,10,11,7,5,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step400140 : Forces 13 101 14 [3,1,0,9,10,11,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341737 : Forces 13 101 13 [3,1,0,9,10,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step400137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400138⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400139⟩, step400140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245640 : Forces 13 101 12 [3,1,0,9,10,11,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341737
  decide +kernel

theorem step400141 : Forces 13 101 14 [3,1,0,9,10,0,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400142 : Forces 13 101 14 [3,1,13,9,10,0,7,5,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400143 : Forces 13 101 14 [3,1,0,9,10,13,7,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400144 : Forces 13 101 14 [3,1,0,9,10,0,7,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341738 : Forces 13 101 13 [3,1,0,9,10,0,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400142⟩, True.intro⟩, True.intro⟩, step400143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245641 : Forces 13 101 12 [3,1,0,9,10,0,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341738
  decide +kernel

theorem step245642 : Forces 13 101 12 [3,1,0,9,10,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160947 : Forces 13 101 11 [3,1,0,9,10,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245639⟩, True.intro⟩, True.intro⟩, step245640⟩, True.intro⟩, True.intro⟩, step245641⟩, step245642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245643 : Forces 13 101 12 [3,1,0,9,0,10,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245644 : Forces 13 101 12 [3,1,11,9,0,10,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400145 : Forces 13 101 14 [3,1,0,9,11,10,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step400146 : Forces 13 101 14 [3,1,13,9,11,10,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 22 ?_
  decide +kernel

theorem step430647 : Forces 13 101 15 [3,1,0,9,11,10,7,5,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430648 : Forces 13 101 15 [3,1,14,9,11,10,7,5,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step430649 : Forces 13 101 15 [3,1,0,9,11,10,7,5,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step400147 : Forces 13 101 14 [3,1,0,9,11,10,7,5,13,0,6,2] [] Required := by
  refine splitGap ?_ step430647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400148 : Forces 13 101 14 [3,1,0,9,11,10,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step341739 : Forces 13 101 13 [3,1,0,9,11,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step400145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400147⟩, step400148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245645 : Forces 13 101 12 [3,1,0,9,11,10,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341739
  decide +kernel

theorem step400149 : Forces 13 101 14 [3,1,0,9,0,10,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400150 : Forces 13 101 14 [3,1,13,9,0,10,7,5,11,0,6,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step400151 : Forces 13 101 14 [3,1,0,9,13,10,7,5,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step400152 : Forces 13 101 14 [3,1,0,9,0,10,7,5,11,13,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step341740 : Forces 13 101 13 [3,1,0,9,0,10,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400150⟩, True.intro⟩, step400151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245646 : Forces 13 101 12 [3,1,0,9,0,10,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341740
  decide +kernel

theorem step245647 : Forces 13 101 12 [3,1,0,9,0,10,7,5,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160948 : Forces 13 101 11 [3,1,0,9,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245644⟩, True.intro⟩, step245645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245646⟩, step245647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245648 : Forces 13 101 12 [3,1,0,9,0,0,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245649 : Forces 13 101 12 [3,1,11,9,0,0,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step400153 : Forces 13 101 14 [3,1,0,9,11,0,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400154 : Forces 13 101 14 [3,1,13,9,11,0,7,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400155 : Forces 13 101 14 [3,1,0,9,11,13,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step400156 : Forces 13 101 14 [3,1,0,9,11,0,7,5,10,13,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341741 : Forces 13 101 13 [3,1,0,9,11,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400154⟩, True.intro⟩, True.intro⟩, step400155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245650 : Forces 13 101 12 [3,1,0,9,11,0,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341741
  decide +kernel

theorem step400157 : Forces 13 101 14 [3,1,0,9,0,11,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400158 : Forces 13 101 14 [3,1,13,9,0,11,7,5,10,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step400159 : Forces 13 101 14 [3,1,0,9,13,11,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400160 : Forces 13 101 14 [3,1,0,9,0,11,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step341742 : Forces 13 101 13 [3,1,0,9,0,11,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400158⟩, True.intro⟩, step400159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245651 : Forces 13 101 12 [3,1,0,9,0,11,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341742
  decide +kernel

theorem step245652 : Forces 13 101 12 [3,1,0,9,0,0,7,5,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160949 : Forces 13 101 11 [3,1,0,9,0,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245649⟩, True.intro⟩, step245650⟩, step245651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245653 : Forces 13 101 12 [3,1,0,9,0,0,7,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245654 : Forces 13 101 12 [3,1,11,9,0,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400161 : Forces 13 101 14 [3,1,0,9,11,0,7,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400162 : Forces 13 101 14 [3,1,13,9,11,0,7,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step400163 : Forces 13 101 14 [3,1,0,9,11,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step400164 : Forces 13 101 14 [3,1,0,9,11,0,7,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step341743 : Forces 13 101 13 [3,1,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step400161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400162⟩, True.intro⟩, True.intro⟩, step400163⟩, True.intro⟩, True.intro⟩, step400164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245655 : Forces 13 101 12 [3,1,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step341743
  decide +kernel

theorem step245656 : Forces 13 101 12 [3,1,0,9,0,11,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step245657 : Forces 13 101 12 [3,1,0,9,0,0,7,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160950 : Forces 13 101 11 [3,1,0,9,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245654⟩, True.intro⟩, step245655⟩, step245656⟩, True.intro⟩, True.intro⟩, step245657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96179 : Forces 13 101 10 [3,1,0,9,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160946⟩, True.intro⟩, step160947⟩, step160948⟩, True.intro⟩, True.intro⟩, step160949⟩, step160950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160951 : Forces 13 101 11 [3,1,0,0,9,0,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160952 : Forces 13 101 11 [3,1,10,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x653252822318a2c420c2104),(2857,p 0x2e99294063182108),(1428,p 0x1294863182108)] ?_
  decide +kernel

theorem step245658 : Forces 13 101 12 [3,1,0,10,9,0,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245659 : Forces 13 101 12 [3,1,11,10,9,0,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400165 : Forces 13 101 14 [3,1,0,10,9,11,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step400166 : Forces 13 101 14 [3,1,13,10,9,11,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step400167 : Forces 13 101 14 [3,1,0,10,9,11,7,5,13,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step400168 : Forces 13 101 14 [3,1,0,10,9,11,7,5,0,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341744 : Forces 13 101 13 [3,1,0,10,9,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step400165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400167⟩, step400168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245660 : Forces 13 101 12 [3,1,0,10,9,11,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341744
  decide +kernel

theorem step400169 : Forces 13 101 14 [3,1,0,10,9,0,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400170 : Forces 13 101 14 [3,1,13,10,9,0,7,5,11,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step430650 : Forces 13 101 15 [3,1,0,10,9,13,7,5,11,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430651 : Forces 13 101 15 [3,1,14,10,9,13,7,5,11,0,6,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step430652 : Forces 13 101 15 [3,1,0,10,9,13,7,5,11,14,6,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step400171 : Forces 13 101 14 [3,1,0,10,9,13,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step430650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400172 : Forces 13 101 14 [3,1,0,10,9,0,7,5,11,13,6,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step341745 : Forces 13 101 13 [3,1,0,10,9,0,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400170⟩, True.intro⟩, True.intro⟩, step400171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245661 : Forces 13 101 12 [3,1,0,10,9,0,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341745
  decide +kernel

theorem step245662 : Forces 13 101 12 [3,1,0,10,9,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step160953 : Forces 13 101 11 [3,1,0,10,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245659⟩, True.intro⟩, True.intro⟩, step245660⟩, True.intro⟩, True.intro⟩, step245661⟩, step245662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245663 : Forces 13 101 12 [3,1,0,0,9,10,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245664 : Forces 13 101 12 [3,1,11,0,9,10,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400173 : Forces 13 101 14 [3,1,0,11,9,10,7,5,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step400174 : Forces 13 101 14 [3,1,13,11,9,10,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step430653 : Forces 13 101 15 [3,1,0,11,9,10,7,5,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430654 : Forces 13 101 15 [3,1,14,11,9,10,7,5,13,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step430655 : Forces 13 101 15 [3,1,0,11,9,10,7,5,13,14,6,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step400175 : Forces 13 101 14 [3,1,0,11,9,10,7,5,13,0,6,2] [] Required := by
  refine splitGap ?_ step430653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400176 : Forces 13 101 14 [3,1,0,11,9,10,7,5,0,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341746 : Forces 13 101 13 [3,1,0,11,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step400173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400175⟩, step400176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245665 : Forces 13 101 12 [3,1,0,11,9,10,7,5,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341746
  decide +kernel

theorem step400177 : Forces 13 101 14 [3,1,0,0,9,10,7,5,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400178 : Forces 13 101 14 [3,1,13,0,9,10,7,5,11,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step400179 : Forces 13 101 14 [3,1,0,13,9,10,7,5,11,0,6,2] [] Required := by
  refine collision 3 5 5 8 22 ?_
  decide +kernel

theorem step400180 : Forces 13 101 14 [3,1,0,0,9,10,7,5,11,13,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step341747 : Forces 13 101 13 [3,1,0,0,9,10,7,5,11,0,6,2] [] Required := by
  refine splitGap ?_ step400177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400178⟩, step400179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245666 : Forces 13 101 12 [3,1,0,0,9,10,7,5,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341747
  decide +kernel

theorem step245667 : Forces 13 101 12 [3,1,0,0,9,10,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160954 : Forces 13 101 11 [3,1,0,0,9,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245664⟩, step245665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245666⟩, step245667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245668 : Forces 13 101 12 [3,1,0,0,9,0,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245669 : Forces 13 101 12 [3,1,11,0,9,0,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step400181 : Forces 13 101 14 [3,1,0,11,9,0,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step400182 : Forces 13 101 14 [3,1,13,11,9,0,7,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step400183 : Forces 13 101 14 [3,1,0,11,9,13,7,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step400184 : Forces 13 101 14 [3,1,0,11,9,0,7,5,10,13,6,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341748 : Forces 13 101 13 [3,1,0,11,9,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400182⟩, True.intro⟩, True.intro⟩, step400183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245670 : Forces 13 101 12 [3,1,0,11,9,0,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341748
  decide +kernel

theorem step400185 : Forces 13 101 14 [3,1,0,0,9,11,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400186 : Forces 13 101 14 [3,1,13,0,9,11,7,5,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step400187 : Forces 13 101 14 [3,1,0,13,9,11,7,5,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step400188 : Forces 13 101 14 [3,1,0,0,9,11,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step341749 : Forces 13 101 13 [3,1,0,0,9,11,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400186⟩, step400187⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400188⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245671 : Forces 13 101 12 [3,1,0,0,9,11,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341749
  decide +kernel

theorem step245672 : Forces 13 101 12 [3,1,0,0,9,0,7,5,10,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160955 : Forces 13 101 11 [3,1,0,0,9,0,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245669⟩, step245670⟩, True.intro⟩, step245671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245673 : Forces 13 101 12 [3,1,0,0,9,0,7,5,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245674 : Forces 13 101 12 [3,1,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400189 : Forces 13 101 14 [3,1,0,11,9,0,7,5,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400190 : Forces 13 101 14 [3,1,13,11,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step400191 : Forces 13 101 14 [3,1,0,11,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step400192 : Forces 13 101 14 [3,1,0,11,9,0,7,5,13,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step341750 : Forces 13 101 13 [3,1,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step400189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400190⟩, True.intro⟩, True.intro⟩, step400191⟩, True.intro⟩, True.intro⟩, step400192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245675 : Forces 13 101 12 [3,1,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step341750
  decide +kernel

theorem step245676 : Forces 13 101 12 [3,1,0,0,9,11,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step245677 : Forces 13 101 12 [3,1,0,0,9,0,7,5,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step160956 : Forces 13 101 11 [3,1,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step245673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245674⟩, step245675⟩, True.intro⟩, step245676⟩, True.intro⟩, True.intro⟩, step245677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96180 : Forces 13 101 10 [3,1,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160952⟩, step160953⟩, True.intro⟩, step160954⟩, True.intro⟩, True.intro⟩, step160955⟩, step160956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160957 : Forces 13 101 11 [3,1,0,0,0,9,7,5,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step160958 : Forces 13 101 11 [3,1,10,0,0,9,7,5,0,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xcaa4a5025271a58841842082102),(1666,p 0x5d32528162108)] ?_
  decide +kernel

theorem step245678 : Forces 13 101 12 [3,1,0,10,0,9,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step245679 : Forces 13 101 12 [3,1,11,10,0,9,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245680 : Forces 13 101 12 [3,1,0,10,11,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step245681 : Forces 13 101 12 [3,1,0,10,0,9,7,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step400193 : Forces 13 101 14 [3,1,0,10,0,9,7,5,0,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400194 : Forces 13 101 14 [3,1,13,10,0,9,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step430656 : Forces 13 101 15 [3,1,0,10,13,9,7,5,0,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430657 : Forces 13 101 15 [3,1,14,10,13,9,7,5,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x264a50)] ?_
  decide +kernel

theorem step430658 : Forces 13 101 15 [3,1,0,10,13,9,7,5,14,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step400195 : Forces 13 101 14 [3,1,0,10,13,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step430656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400196 : Forces 13 101 14 [3,1,0,10,0,9,7,5,13,11,6,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step341751 : Forces 13 101 13 [3,1,0,10,0,9,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step400193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400194⟩, True.intro⟩, step400195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245682 : Forces 13 101 12 [3,1,0,10,0,9,7,5,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step341751
  decide +kernel

theorem step160959 : Forces 13 101 11 [3,1,0,10,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245679⟩, True.intro⟩, step245680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245681⟩, step245682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245683 : Forces 13 101 12 [3,1,0,0,10,9,7,5,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step245684 : Forces 13 101 12 [3,1,11,0,10,9,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245685 : Forces 13 101 12 [3,1,0,11,10,9,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step245686 : Forces 13 101 12 [3,1,0,0,10,9,7,5,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step245687 : Forces 13 101 12 [3,1,0,0,10,9,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step160960 : Forces 13 101 11 [3,1,0,0,10,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step245683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245684⟩, step245685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245686⟩, step245687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245688 : Forces 13 101 12 [3,1,0,0,0,9,7,5,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245689 : Forces 13 101 12 [3,1,11,0,0,9,7,5,10,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step400197 : Forces 13 101 14 [3,1,0,11,0,9,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400198 : Forces 13 101 14 [3,1,13,11,0,9,7,5,10,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1931491a2948),(5000,p 0x294a)] ?_
  decide +kernel

theorem step400199 : Forces 13 101 14 [3,1,0,11,13,9,7,5,10,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step400200 : Forces 13 101 14 [3,1,0,11,0,9,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step341752 : Forces 13 101 13 [3,1,0,11,0,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400198⟩, True.intro⟩, step400199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245690 : Forces 13 101 12 [3,1,0,11,0,9,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341752
  decide +kernel

theorem step400201 : Forces 13 101 14 [3,1,0,0,11,9,7,5,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step400202 : Forces 13 101 14 [3,1,13,0,11,9,7,5,10,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step430659 : Forces 13 101 15 [3,1,0,13,11,9,7,5,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step430660 : Forces 13 101 15 [3,1,14,13,11,9,7,5,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step430661 : Forces 13 101 15 [3,1,0,13,11,9,7,5,10,14,6,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step400203 : Forces 13 101 14 [3,1,0,13,11,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step430659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400204 : Forces 13 101 14 [3,1,0,0,11,9,7,5,10,13,6,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step341753 : Forces 13 101 13 [3,1,0,0,11,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step400201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400202⟩, step400203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245691 : Forces 13 101 12 [3,1,0,0,11,9,7,5,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341753
  decide +kernel

theorem step245692 : Forces 13 101 12 [3,1,0,0,0,9,7,5,10,11,6,2] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step160961 : Forces 13 101 11 [3,1,0,0,0,9,7,5,10,0,6,2] [] Required := by
  refine splitGap ?_ step245688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245689⟩, step245690⟩, step245691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160962 : Forces 13 101 11 [3,1,0,0,0,9,7,5,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step96181 : Forces 13 101 10 [3,1,0,0,0,9,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step160957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160958⟩, step160959⟩, step160960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160961⟩, step160962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160963 : Forces 13 101 11 [3,1,0,0,0,0,7,5,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step160964 : Forces 13 101 11 [3,1,10,0,0,0,7,5,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step245693 : Forces 13 101 12 [3,1,0,10,0,0,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step245694 : Forces 13 101 12 [3,1,11,10,0,0,7,5,9,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step245695 : Forces 13 101 12 [3,1,0,10,11,0,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step400205 : Forces 13 101 14 [3,1,0,10,0,11,7,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400206 : Forces 13 101 14 [3,1,13,10,0,11,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step400207 : Forces 13 101 14 [3,1,0,10,13,11,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step400208 : Forces 13 101 14 [3,1,0,10,0,11,7,5,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step341754 : Forces 13 101 13 [3,1,0,10,0,11,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400206⟩, True.intro⟩, step400207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400208⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245696 : Forces 13 101 12 [3,1,0,10,0,11,7,5,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341754
  decide +kernel

theorem step245697 : Forces 13 101 12 [3,1,0,10,0,0,7,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160965 : Forces 13 101 11 [3,1,0,10,0,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245694⟩, True.intro⟩, step245695⟩, step245696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245698 : Forces 13 101 12 [3,1,0,0,10,0,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step245699 : Forces 13 101 12 [3,1,11,0,10,0,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245700 : Forces 13 101 12 [3,1,0,11,10,0,7,5,9,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step245701 : Forces 13 101 12 [3,1,0,0,10,11,7,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step245702 : Forces 13 101 12 [3,1,0,0,10,0,7,5,9,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160966 : Forces 13 101 11 [3,1,0,0,10,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245699⟩, step245700⟩, True.intro⟩, step245701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245703 : Forces 13 101 12 [3,1,0,0,0,10,7,5,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step245704 : Forces 13 101 12 [3,1,11,0,0,10,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step400209 : Forces 13 101 14 [3,1,0,11,0,10,7,5,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step400210 : Forces 13 101 14 [3,1,13,11,0,10,7,5,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step443795 : Forces 13 101 16 [3,1,0,11,13,10,7,5,9,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step443796 : Forces 13 101 16 [3,1,15,11,13,10,7,5,9,0,6,2] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step443797 : Forces 13 101 16 [3,1,0,11,13,10,7,5,9,15,6,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step430662 : Forces 13 101 15 [3,1,0,11,13,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step443795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400211 : Forces 13 101 14 [3,1,0,11,13,10,7,5,9,0,6,2] [] Required := by
  refine advance 7 9 ?_ step430662
  decide +kernel

theorem step400212 : Forces 13 101 14 [3,1,0,11,0,10,7,5,9,13,6,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step341755 : Forces 13 101 13 [3,1,0,11,0,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step400209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400210⟩, True.intro⟩, step400211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245705 : Forces 13 101 12 [3,1,0,11,0,10,7,5,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step341755
  decide +kernel

theorem step245706 : Forces 13 101 12 [3,1,0,0,11,10,7,5,9,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step245707 : Forces 13 101 12 [3,1,0,0,0,10,7,5,9,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160967 : Forces 13 101 11 [3,1,0,0,0,10,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step245703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245704⟩, step245705⟩, step245706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step245707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160968 : Forces 13 101 11 [3,1,0,0,0,0,7,5,9,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step96182 : Forces 13 101 10 [3,1,0,0,0,0,7,5,9,0,6,2] [] Required := by
  refine splitGap ?_ step160963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160964⟩, step160965⟩, step160966⟩, step160967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160969 : Forces 13 101 11 [3,1,0,0,0,0,7,5,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step160970 : Forces 13 101 11 [3,1,10,0,0,0,7,5,0,9,6,2] [] Required := by
  refine priced 2 [(2,p 0x2529162108)] ?_
  decide +kernel

theorem step245708 : Forces 13 101 12 [3,1,0,10,0,0,7,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step245709 : Forces 13 101 12 [3,1,11,10,0,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step400213 : Forces 13 101 14 [3,1,0,10,11,0,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400214 : Forces 13 101 14 [3,1,13,10,11,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430663 : Forces 13 101 15 [3,1,0,10,11,13,7,5,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430664 : Forces 13 101 15 [3,1,14,10,11,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430665 : Forces 13 101 15 [3,1,0,10,11,13,7,5,14,9,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step400215 : Forces 13 101 14 [3,1,0,10,11,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step430663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400216 : Forces 13 101 14 [3,1,0,10,11,0,7,5,13,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341756 : Forces 13 101 13 [3,1,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400214⟩, True.intro⟩, True.intro⟩, step400215⟩, True.intro⟩, True.intro⟩, step400216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245710 : Forces 13 101 12 [3,1,0,10,11,0,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step341756
  decide +kernel

theorem step400217 : Forces 13 101 14 [3,1,0,10,0,11,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step400218 : Forces 13 101 14 [3,1,13,10,0,11,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400219 : Forces 13 101 14 [3,1,0,10,13,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step400220 : Forces 13 101 14 [3,1,0,10,0,11,7,5,13,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step341757 : Forces 13 101 13 [3,1,0,10,0,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400218⟩, True.intro⟩, step400219⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400220⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245711 : Forces 13 101 12 [3,1,0,10,0,11,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step341757
  decide +kernel

theorem step245712 : Forces 13 101 12 [3,1,0,10,0,0,7,5,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step160971 : Forces 13 101 11 [3,1,0,10,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step245708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245709⟩, True.intro⟩, step245710⟩, step245711⟩, True.intro⟩, True.intro⟩, step245712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245713 : Forces 13 101 12 [3,1,0,0,10,0,7,5,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245714 : Forces 13 101 12 [3,1,11,0,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step400221 : Forces 13 101 14 [3,1,0,11,10,0,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step400222 : Forces 13 101 14 [3,1,13,11,10,0,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step430666 : Forces 13 101 15 [3,1,0,11,10,13,7,5,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430667 : Forces 13 101 15 [3,1,14,11,10,13,7,5,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step430668 : Forces 13 101 15 [3,1,0,11,10,13,7,5,14,9,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step400223 : Forces 13 101 14 [3,1,0,11,10,13,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step430666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step400224 : Forces 13 101 14 [3,1,0,11,10,0,7,5,13,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step341758 : Forces 13 101 13 [3,1,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400222⟩, True.intro⟩, True.intro⟩, step400223⟩, True.intro⟩, True.intro⟩, step400224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245715 : Forces 13 101 12 [3,1,0,11,10,0,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step341758
  decide +kernel

theorem step400225 : Forces 13 101 14 [3,1,0,0,10,11,7,5,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step400226 : Forces 13 101 14 [3,1,13,0,10,11,7,5,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step400227 : Forces 13 101 14 [3,1,0,13,10,11,7,5,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step400228 : Forces 13 101 14 [3,1,0,0,10,11,7,5,13,9,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step341759 : Forces 13 101 13 [3,1,0,0,10,11,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step400225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step400226⟩, step400227⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step400228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245716 : Forces 13 101 12 [3,1,0,0,10,11,7,5,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step341759
  decide +kernel

theorem step245717 : Forces 13 101 12 [3,1,0,0,10,0,7,5,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160972 : Forces 13 101 11 [3,1,0,0,10,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step245713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245714⟩, step245715⟩, True.intro⟩, step245716⟩, True.intro⟩, True.intro⟩, step245717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160973 : Forces 13 101 11 [3,1,0,0,0,10,7,5,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step160974 : Forces 13 101 11 [3,1,0,0,0,0,7,5,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step96183 : Forces 13 101 10 [3,1,0,0,0,0,7,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step160969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160970⟩, step160971⟩, step160972⟩, step160973⟩, True.intro⟩, True.intro⟩, step160974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46866 : Forces 13 101 9 [3,1,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step96177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96178⟩, step96179⟩, step96180⟩, step96181⟩, True.intro⟩, True.intro⟩, step96182⟩, step96183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20456 : Forces 13 101 8 [3,1,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step46866
  decide +kernel

end Pure13L101

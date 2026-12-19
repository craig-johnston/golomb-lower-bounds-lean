import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22241 : Forces 14 118 10 [3,1,0,0,0,0,7,5,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step22242 : Forces 14 118 10 [3,1,9,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0xdb6a94940949c8a258a41842082102),(1428,p 0x5d54c94a06962108)] ?_
  decide +kernel

theorem step41631 : Forces 14 118 11 [3,1,0,9,0,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step41632 : Forces 14 118 11 [3,1,10,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(376,p 0x6db6cb4a0524e4d11ca40a51852882942),(422,p 0x6db64a4a0524e4d11ca40a51852882942),(94,p 0xdb6b92940949c89e3148),(235,p 0xdb2a92940949c89e2948),(141,p 0x1b5d5252822394a),(47,p 0x1b55325281e314a),(93,p 0x6d525291e294a),(47,p 0x16b5894a4318c)] ?_
  decide +kernel

theorem step41633 : Forces 14 118 11 [3,1,0,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 102 [(5,p 0x6db6cb4a0524e4c831441882c518828c2),(5,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0x6db54a4a04a4e44731431882c518828c2),(1,p 0x6d54c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step41634 : Forces 14 118 11 [3,1,0,9,0,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x6db6cd4a05a4e292626494834618830c2),(833,p 0x36daa525025271e314824418820c2),(278,p 0x36baa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step41635 : Forces 14 118 11 [3,1,0,9,0,0,7,5,10,0,0,6,2] [] Required := by
  refine priced 9999 [(139,p 0x6db35491aa40c51caa6494834618830c2),(278,p 0x6db354916a40a51c9a641482c518828c2),(277,p 0x6db354916a40a51c9a239482c518828c2),(556,p 0x1b5ca52489a294824418820c2)] ?_
  decide +kernel

theorem step41636 : Forces 14 118 11 [3,1,0,9,0,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(222,p 0x6cd5a8d96940a49c9a241482c518828c2),(222,p 0x6cd5a8d96940a49c9a239482c518828c2),(223,p 0x6cd5a8b94940a49c9a239482c518828c2),(444,p 0x6cd5a8a94940949c89e314824418820c2),(222,p 0x6cd5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step79754 : Forces 14 118 12 [3,1,0,9,0,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step79755 : Forces 14 118 12 [3,1,11,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step79756 : Forces 14 118 12 [3,1,0,9,11,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 9999 [(430,p 0x1b6cb4a0524e4c831441882c518828c2),(538,p 0x1b5ca4a0524e4c831439882c518828c2),(107,p 0x1b5ca4a0524e44831431882c518828c2),(108,p 0x154c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step79757 : Forces 14 118 12 [3,1,0,9,0,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79758 : Forces 14 118 12 [3,1,0,9,0,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79759 : Forces 14 118 12 [3,1,0,9,0,0,7,5,0,11,10,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step41637 : Forces 14 118 11 [3,1,0,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79755⟩, True.intro⟩, step79756⟩, step79757⟩, True.intro⟩, True.intro⟩, step79758⟩, step79759⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22243 : Forces 14 118 10 [3,1,0,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41632⟩, True.intro⟩, step41633⟩, step41634⟩, True.intro⟩, True.intro⟩, step41635⟩, step41636⟩, step41637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41638 : Forces 14 118 11 [3,1,0,0,9,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step41639 : Forces 14 118 11 [3,1,10,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(909,p 0x6db54a4a04a4e44831468a41852082902),(1818,p 0xbaa4a523463142108),(2728,p 0xbaa4a52)] ?_
  decide +kernel

theorem step41640 : Forces 14 118 11 [3,1,0,10,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 102 [(5,p 0x6db6cb4a0524e4c831441882c518828c2),(5,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0x6db54a4a04a4e44731431882c518828c2),(1,p 0x6d54c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step41641 : Forces 14 118 11 [3,1,0,0,9,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x6db6cb4a0524e292612929134618830c2),(435,p 0x1b6d5292812938d24418818c2),(434,p 0xdaea92940b1c318818c2),(435,p 0xdaa992940b1c318818c2)] ?_
  decide +kernel

theorem step41642 : Forces 14 118 11 [3,1,0,0,9,0,7,5,10,0,0,6,2] [] Required := by
  refine priced 10000 [(635,p 0x6db354916a40a51c992628f2c518828c2),(317,p 0x6db2d4914a40a51c990628d2c518828c2),(318,p 0x6ca52878c628b1c318818c2),(159,p 0x1b294a0c63091c318818c2)] ?_
  decide +kernel

theorem step41643 : Forces 14 118 11 [3,1,0,0,9,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 10000 [(460,p 0x6cd5a8c96940a49c990628f2c518828c2),(115,p 0x6cd5a8b94940a49c990628d2c518828c2),(230,p 0x6cd5a8b94940a49c890628d24418820c2),(115,p 0x6cd5a8a94940949c890628d24418820c2),(229,p 0x6cd5a8a94940949c890628b24418820c2),(230,p 0x6cd5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step79760 : Forces 14 118 12 [3,1,0,0,9,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step79761 : Forces 14 118 12 [3,1,11,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step79762 : Forces 14 118 12 [3,1,0,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 9999 [(430,p 0x1b6cb4a0524e4c831441882c518828c2),(538,p 0x1b5ca4a0524e4c831439882c518828c2),(107,p 0x1b5ca4a0524e44831431882c518828c2),(108,p 0x154c94a0318c1c318818c2)] ?_
  decide +kernel

theorem step79763 : Forces 14 118 12 [3,1,0,0,9,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79764 : Forces 14 118 12 [3,1,0,0,9,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step79765 : Forces 14 118 12 [3,1,0,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine priced 10002 [(476,p 0xd96940a49c990628f2c518828c2),(476,p 0xa94940949c890628d24418820c2),(477,p 0xa94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step41644 : Forces 14 118 11 [3,1,0,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step79760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79761⟩, step79762⟩, True.intro⟩, step79763⟩, True.intro⟩, True.intro⟩, step79764⟩, step79765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22244 : Forces 14 118 10 [3,1,0,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step41638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41639⟩, step41640⟩, True.intro⟩, step41641⟩, True.intro⟩, True.intro⟩, step41642⟩, step41643⟩, step41644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22245 : Forces 14 118 10 [3,1,0,0,0,9,7,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(91,p 0xdb6d9a940a49c524c4d12c418820c2),(457,p 0xdb6a94940a49c4a4c44f2c418820c2),(457,p 0xdb6a94940949c4a4c44d24418820c2),(411,p 0x6db54a4a04a4e3cd24418820c2),(319,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step22246 : Forces 14 118 10 [3,1,0,0,0,0,7,5,9,0,0,6,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step22247 : Forces 14 118 10 [3,1,0,0,0,0,7,5,0,9,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xd9ab51b2d2814939344f2c518828c2),(209,p 0xd9ab517292814939144d2c518828c2),(208,p 0xd9ab517292814939144d24418820c2),(417,p 0xd9ab515292814939144d24418820c2),(208,p 0xd9ab51529281493913cd24418820c2),(208,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step41645 : Forces 14 118 11 [3,1,0,0,0,0,7,5,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step41646 : Forces 14 118 11 [3,1,10,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x36a94940949c89e68841842082102),(1,p 0x174c94a079a2108),(1,p 0x5532528162108)] ?_
  decide +kernel

theorem step79766 : Forces 14 118 12 [3,1,0,10,0,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step79767 : Forces 14 118 12 [3,1,11,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step158238 : Forces 14 118 14 [3,1,0,10,11,0,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step158239 : Forces 14 118 14 [3,1,13,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158240 : Forces 14 118 14 [3,1,0,10,11,13,7,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d96940a49c4a4c2c518828c2),(741,p 0x1b54a4a04a4e24418820c2),(741,p 0x174c94a04a4e1c318818c2)] ?_
  decide +kernel

theorem step158241 : Forces 14 118 14 [3,1,0,10,11,0,7,5,13,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c831441882c518828c2),(834,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step158242 : Forces 14 118 14 [3,1,0,10,11,0,7,5,0,13,9,6,2] [] Required := by
  refine priced 4998 [(128,p 0x6cd4a05a4e4c831439882c518828c2),(641,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step127879 : Forces 14 118 13 [3,1,0,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158239⟩, True.intro⟩, True.intro⟩, step158240⟩, True.intro⟩, True.intro⟩, step158241⟩, step158242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79768 : Forces 14 118 12 [3,1,0,10,11,0,7,5,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step127879
  decide +kernel

theorem step79769 : Forces 14 118 12 [3,1,0,10,0,11,7,5,0,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step79770 : Forces 14 118 12 [3,1,0,10,0,0,7,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c9a239482c518828c2),(834,p 0x294a1e294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step79771 : Forces 14 118 12 [3,1,0,10,0,0,7,5,0,11,9,6,2] [] Required := by
  refine priced 4998 [(128,p 0xd9a940b49c9a239482c518828c2),(641,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step41647 : Forces 14 118 11 [3,1,0,10,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step79766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79767⟩, True.intro⟩, step79768⟩, step79769⟩, True.intro⟩, True.intro⟩, step79770⟩, step79771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79772 : Forces 14 118 12 [3,1,0,0,10,0,7,5,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step79773 : Forces 14 118 12 [3,1,11,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step158243 : Forces 14 118 14 [3,1,0,11,10,0,7,5,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step158244 : Forces 14 118 14 [3,1,13,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158245 : Forces 14 118 14 [3,1,0,11,10,13,7,5,0,0,9,6,2] [] Required := by
  refine priced 9999 [(370,p 0x36d96940a49c4a4c2c518828c2),(741,p 0x1b54a4a04a4e24418820c2),(741,p 0x174c94a04a4e1c318818c2)] ?_
  decide +kernel

theorem step158246 : Forces 14 118 14 [3,1,0,11,10,0,7,5,13,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9aa48b520528e4c831441882c518828c2),(834,p 0xa528398c1c318818c2)] ?_
  decide +kernel

theorem step158247 : Forces 14 118 14 [3,1,0,11,10,0,7,5,0,13,9,6,2] [] Required := by
  refine priced 10002 [(476,p 0x6cb4a0524e4c831439882c518828c2),(953,p 0x54a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step127880 : Forces 14 118 13 [3,1,0,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step158243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158244⟩, True.intro⟩, True.intro⟩, step158245⟩, True.intro⟩, True.intro⟩, step158246⟩, step158247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79774 : Forces 14 118 12 [3,1,0,11,10,0,7,5,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step127880
  decide +kernel

theorem step79775 : Forces 14 118 12 [3,1,0,0,10,11,7,5,0,0,9,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x6d5292812938d24418820c2),(476,p 0x2a99294091c318818c2),(952,p 0x154c94a02108)] ?_
  decide +kernel

theorem step79776 : Forces 14 118 12 [3,1,0,0,10,0,7,5,11,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step79777 : Forces 14 118 12 [3,1,0,0,10,0,7,5,0,11,9,6,2] [] Required := by
  refine priced 10003 [(357,p 0xd96940a49c890628d2c518828c2),(179,p 0xb94940949c890628d2c518820c2),(893,p 0xb94940949c890628d24418820c2)] ?_
  decide +kernel

theorem step41648 : Forces 14 118 11 [3,1,0,0,10,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step79772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79773⟩, step79774⟩, True.intro⟩, step79775⟩, True.intro⟩, True.intro⟩, step79776⟩, step79777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41649 : Forces 14 118 11 [3,1,0,0,0,10,7,5,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step41650 : Forces 14 118 11 [3,1,0,0,0,0,7,5,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step41651 : Forces 14 118 11 [3,1,0,0,0,0,7,5,0,10,9,6,2] [] Required := by
  refine priced 10002 [(68,p 0x1b35281a93974d12c518828c2),(136,p 0x1b352816939344d2c518828c2),(1225,p 0x1529281293913cd24418820c2),(136,p 0x1529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22248 : Forces 14 118 10 [3,1,0,0,0,0,7,5,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step41645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41646⟩, step41647⟩, step41648⟩, step41649⟩, True.intro⟩, True.intro⟩, step41650⟩, step41651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12037 : Forces 14 118 9 [3,1,0,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step22241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22242⟩, step22243⟩, step22244⟩, step22245⟩, True.intro⟩, True.intro⟩, step22246⟩, step22247⟩, step22248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5169 : Forces 14 118 8 [3,1,0,0,0,0,7,5,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12037
  decide +kernel

theorem step5170 : Forces 14 118 8 [3,1,0,0,0,0,0,5,7,0,0,6,2] [] Required := by
  refine priced 10003 [(312,p 0x1b6cd5246a905d54d134618830c2),(41,p 0x1b6cd5246a905d34d134618830c2),(164,p 0x1b6cd5246a905534d134618830c2),(41,p 0x1b6cd5246a905534d134618828c2),(49,p 0x1b6cd524629055344d2c518828c2),(263,p 0x1b5ca52452904d134b24418820c2),(443,p 0x36529444d2c91c318818c2),(32,p 0x16b5863182108)] ?_
  decide +kernel

theorem step22249 : Forces 14 118 10 [3,1,0,0,0,0,0,5,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step22250 : Forces 14 118 10 [3,1,9,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ab51729282689e68a41852082102),(769,p 0xd9ab51529282689a58841842082102),(1539,p 0x94a479a294a),(769,p 0x1a294a)] ?_
  decide +kernel

theorem step22251 : Forces 14 118 10 [3,1,0,9,0,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d282a9a2394834518828c2),(1,p 0xd9ab51529282689e314824418820c2)] ?_
  decide +kernel

theorem step41652 : Forces 14 118 11 [3,1,0,0,9,0,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step41653 : Forces 14 118 11 [3,1,10,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(435,p 0x6cd5a8d9694154c831468a41852082902),(435,p 0x6cd5a8b94941544831468a41852082902),(217,p 0x6cd5a8a94941344731468841842082102),(217,p 0x366ad454a4a09a2398a2c420c2104),(1087,p 0x318c)] ?_
  decide +kernel

theorem step41654 : Forces 14 118 11 [3,1,0,10,9,0,0,5,0,7,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8d9694154c8314398834518828c2),(1,p 0x6cd5a8a949413447314318824418820c2)] ?_
  decide +kernel

theorem step79778 : Forces 14 118 12 [3,1,0,0,9,10,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158248 : Forces 14 118 14 [3,1,11,0,9,10,0,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158249 : Forces 14 118 14 [3,1,11,13,9,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172423 : Forces 14 118 15 [3,1,11,0,9,10,13,5,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172424 : Forces 14 118 15 [3,1,11,14,9,10,13,5,0,7,0,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step172425 : Forces 14 118 15 [3,1,11,0,9,10,13,5,14,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step172426 : Forces 14 118 15 [3,1,11,0,9,10,13,5,0,7,14,6,2] [] Required := by
  refine priced 4 [(1,p 0x2a52502c420c2104)] ?_
  decide +kernel

theorem step158250 : Forces 14 118 14 [3,1,11,0,9,10,13,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step172423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172425⟩, True.intro⟩, step172426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158251 : Forces 14 118 14 [3,1,11,0,9,10,0,5,13,7,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step158252 : Forces 14 118 14 [3,1,11,0,9,10,0,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step127881 : Forces 14 118 13 [3,1,11,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step158248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158249⟩, True.intro⟩, True.intro⟩, step158250⟩, True.intro⟩, step158251⟩, True.intro⟩, step158252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79779 : Forces 14 118 12 [3,1,11,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step127881
  decide +kernel

theorem step79780 : Forces 14 118 12 [3,1,0,11,9,10,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(222,p 0x1b356a2e52504c839841ca2c518828c2)] ?_
  decide +kernel

theorem step79781 : Forces 14 118 12 [3,1,0,0,9,10,11,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(177,p 0x366ad46cd4a05a4e292614929134618830c2),(265,p 0x1b356a2e5250292712930d2c518828c2),(620,p 0xd9ab515292812938d24418820c2),(354,p 0xd9ab515292812938b24418818c2)] ?_
  decide +kernel

theorem step79782 : Forces 14 118 12 [3,1,0,0,9,10,0,5,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79783 : Forces 14 118 12 [3,1,0,0,9,10,0,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41655 : Forces 14 118 11 [3,1,0,0,9,10,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79779⟩, step79780⟩, True.intro⟩, True.intro⟩, step79781⟩, True.intro⟩, step79782⟩, True.intro⟩, step79783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41656 : Forces 14 118 11 [3,1,0,0,9,0,10,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(460,p 0x6cd5a8c96940a49c990628f2c518828c2),(115,p 0x6cd5a8b94940a49c990628d2c518828c2),(230,p 0x6cd5a8b94940a49c890628d24418820c2),(115,p 0x6cd5a8a94940949c890628d24418820c2),(229,p 0x6cd5a8a94940949c890628b24418820c2),(230,p 0x6cd5a8a94940949c88e628b24418820c2)] ?_
  decide +kernel

theorem step41657 : Forces 14 118 11 [3,1,0,0,9,0,0,5,10,7,0,6,2] [] Required := by
  refine priced 9998 [(294,p 0x6cd5a86ad235682ea94629134618830c2),(235,p 0x6cd5a86ad235682a990628f34518828c2),(59,p 0x6cd5a86ad22d682a990628f34518828c2),(236,p 0x6cd5a86ad22d682a990628d2c518828c2),(58,p 0x366ad42d692a990628d2c518828c2)] ?_
  decide +kernel

theorem step41658 : Forces 14 118 11 [3,1,0,0,9,0,0,5,0,7,10,6,2] [] Required := by
  refine priced 10000 [(172,p 0x1b35282a990629134618828c2),(173,p 0x1b31282a990628f2c518828c2),(517,p 0x17292826890628d2c518820c2),(172,p 0x17292826890628d24418818c2),(518,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22252 : Forces 14 118 10 [3,1,0,0,9,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41653⟩, step41654⟩, True.intro⟩, step41655⟩, step41656⟩, True.intro⟩, step41657⟩, True.intro⟩, step41658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41659 : Forces 14 118 11 [3,1,0,0,0,9,0,5,0,7,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step41660 : Forces 14 118 11 [3,1,10,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941320e61a58841842082102),(1666,p 0x4a521ce7162108),(3334,p 0x294a)] ?_
  decide +kernel

theorem step41661 : Forces 14 118 11 [3,1,0,10,0,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618828c2),(416,p 0x6cd5a8a94941320e61e31482c418820c2),(417,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step79784 : Forces 14 118 12 [3,1,0,0,10,9,0,5,0,7,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step158253 : Forces 14 118 14 [3,1,11,0,10,9,0,5,0,7,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step158254 : Forces 14 118 14 [3,1,11,13,10,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step172427 : Forces 14 118 15 [3,1,11,0,10,9,13,5,0,7,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step172428 : Forces 14 118 15 [3,1,11,14,10,9,13,5,0,7,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172429 : Forces 14 118 15 [3,1,11,0,10,9,13,5,14,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step172430 : Forces 14 118 15 [3,1,11,0,10,9,13,5,0,7,14,6,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step158255 : Forces 14 118 14 [3,1,11,0,10,9,13,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step172427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172429⟩, True.intro⟩, step172430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158256 : Forces 14 118 14 [3,1,11,0,10,9,0,5,13,7,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b356a1ab48d5a0a94730939478c41862083102),(555,p 0x6cd5a8990730739458841842082102)] ?_
  decide +kernel

theorem step158257 : Forces 14 118 14 [3,1,11,0,10,9,0,5,0,7,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step127882 : Forces 14 118 13 [3,1,11,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step158253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158254⟩, True.intro⟩, True.intro⟩, step158255⟩, True.intro⟩, step158256⟩, True.intro⟩, step158257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79785 : Forces 14 118 12 [3,1,11,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step127882
  decide +kernel

theorem step79786 : Forces 14 118 12 [3,1,0,11,10,9,0,5,0,7,0,6,2] [] Required := by
  refine priced 10003 [(167,p 0x366ad46cd4a0a94730839441c834618830c2),(333,p 0x366ad46cd4a0a94730839441c834518828c2),(333,p 0x1b356a2a52504c839841ca2c418820c2),(334,p 0x1b356a2a525044839839ca2c418820c2)] ?_
  decide +kernel

theorem step79787 : Forces 14 118 12 [3,1,0,0,10,9,11,5,0,7,0,6,2] [] Required := by
  refine priced 10000 [(177,p 0x366ad46cd4a05a4e292614929134618830c2),(265,p 0x1b356a2e5250292712930d2c518828c2),(620,p 0xd9ab515292812938d24418820c2),(354,p 0xd9ab515292812938b24418818c2)] ?_
  decide +kernel

theorem step79788 : Forces 14 118 12 [3,1,0,0,10,9,0,5,11,7,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41524e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step79789 : Forces 14 118 12 [3,1,0,0,10,9,0,5,0,7,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41662 : Forces 14 118 11 [3,1,0,0,10,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step79784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79785⟩, step79786⟩, True.intro⟩, True.intro⟩, step79787⟩, True.intro⟩, step79788⟩, True.intro⟩, step79789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41663 : Forces 14 118 11 [3,1,0,0,0,9,10,5,0,7,0,6,2] [] Required := by
  refine priced 9996 [(123,p 0x6cd5a8d96940a49c524c4d134618830c2),(494,p 0x6cd5a8b94940a49c4a4c44d24418820c2),(618,p 0x366ad454a4a04a4e44d24418820c2),(246,p 0x366ad454a4a04a4e3cd24418820c2),(124,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step41664 : Forces 14 118 11 [3,1,0,0,0,9,0,5,10,7,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step41665 : Forces 14 118 11 [3,1,0,0,0,9,0,5,0,7,10,6,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22253 : Forces 14 118 10 [3,1,0,0,0,9,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step41659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41660⟩, step41661⟩, step41662⟩, True.intro⟩, step41663⟩, True.intro⟩, step41664⟩, True.intro⟩, step41665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22254 : Forces 14 118 10 [3,1,0,0,0,0,9,5,0,7,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xd9ab51b2d2814939344f2c518828c2),(209,p 0xd9ab517292814939144d2c518828c2),(208,p 0xd9ab517292814939144d24418820c2),(417,p 0xd9ab515292814939144d24418820c2),(208,p 0xd9ab51529281493913cd24418820c2),(208,p 0xd9ab51529281293913cb24418820c2)] ?_
  decide +kernel

theorem step22255 : Forces 14 118 10 [3,1,0,0,0,0,0,5,9,7,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step22256 : Forces 14 118 10 [3,1,0,0,0,0,0,5,0,7,9,6,2] [] Required := by
  refine priced 10000 [(43,p 0x366a5065544f2c518828c2),(256,p 0x366a5055144d2c518828c2),(43,p 0x2e52504d13cd24418820c2),(1154,p 0x2a52504d13cd24418820c2),(42,p 0x2a52504d134b1c318818c2)] ?_
  decide +kernel

theorem step12038 : Forces 14 118 9 [3,1,0,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step22249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22250⟩, step22251⟩, step22252⟩, step22253⟩, step22254⟩, True.intro⟩, step22255⟩, True.intro⟩, step22256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5171 : Forces 14 118 8 [3,1,0,0,0,0,0,5,0,7,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12038
  decide +kernel

end Pure14L118

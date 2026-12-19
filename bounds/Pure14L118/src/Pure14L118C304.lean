import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29574 : Forces 14 118 11 [1,3,0,9,0,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step29575 : Forces 14 118 11 [1,3,10,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(110,p 0x6db54a4a0524e4d118a40a51852882942),(663,p 0x6db54a4a04a4e44f18a40a51852882942),(56,p 0xdb6a94940949c89e3148),(552,p 0xdb6a94940949c89a2948),(111,p 0xdaea94940949c89a2948),(276,p 0xdaaa92940949c89a2948),(166,p 0xbaaa92940949c8962948),(276,p 0x1755325281e294a)] ?_
  decide +kernel

theorem step54592 : Forces 14 118 12 [1,3,0,9,10,0,7,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54593 : Forces 14 118 12 [1,3,11,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step54594 : Forces 14 118 12 [1,3,0,9,10,11,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step136930 : Forces 14 118 14 [1,3,0,9,10,0,7,5,11,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136931 : Forces 14 118 14 [1,3,13,9,10,0,7,5,11,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step136932 : Forces 14 118 14 [1,3,0,9,10,13,7,5,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step136933 : Forces 14 118 14 [1,3,0,9,10,0,7,5,11,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step136934 : Forces 14 118 14 [1,3,0,9,10,0,7,5,11,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94617 : Forces 14 118 13 [1,3,0,9,10,0,7,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step136930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136931⟩, True.intro⟩, True.intro⟩, step136932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136933⟩, step136934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54595 : Forces 14 118 12 [1,3,0,9,10,0,7,5,11,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94617
  decide +kernel

theorem step136935 : Forces 14 118 14 [1,3,0,9,10,0,7,5,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136936 : Forces 14 118 14 [1,3,13,9,10,0,7,5,0,11,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step136937 : Forces 14 118 14 [1,3,0,9,10,13,7,5,0,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step136938 : Forces 14 118 14 [1,3,0,9,10,0,7,5,13,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step136939 : Forces 14 118 14 [1,3,0,9,10,0,7,5,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94618 : Forces 14 118 13 [1,3,0,9,10,0,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step136935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136936⟩, True.intro⟩, True.intro⟩, step136937⟩, True.intro⟩, True.intro⟩, step136938⟩, True.intro⟩, step136939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54596 : Forces 14 118 12 [1,3,0,9,10,0,7,5,0,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94618
  decide +kernel

theorem step54597 : Forces 14 118 12 [1,3,0,9,10,0,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29576 : Forces 14 118 11 [1,3,0,9,10,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54593⟩, True.intro⟩, True.intro⟩, step54594⟩, True.intro⟩, True.intro⟩, step54595⟩, step54596⟩, step54597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29577 : Forces 14 118 11 [1,3,0,9,0,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e252622314824418820c2)] ?_
  decide +kernel

theorem step54598 : Forces 14 118 12 [1,3,0,9,0,0,7,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step54599 : Forces 14 118 12 [1,3,11,9,0,0,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step136940 : Forces 14 118 14 [1,3,0,9,11,0,7,5,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136941 : Forces 14 118 14 [1,3,13,9,11,0,7,5,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step136942 : Forces 14 118 14 [1,3,0,9,11,13,7,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136943 : Forces 14 118 14 [1,3,0,9,11,0,7,5,10,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step163127 : Forces 14 118 15 [1,3,0,9,11,0,7,5,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163128 : Forces 14 118 15 [1,3,14,9,11,0,7,5,10,0,13,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step163129 : Forces 14 118 15 [1,3,0,9,11,14,7,5,10,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step163130 : Forces 14 118 15 [1,3,0,9,11,0,7,5,10,14,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136944 : Forces 14 118 14 [1,3,0,9,11,0,7,5,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step163127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163128⟩, True.intro⟩, True.intro⟩, step163129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94619 : Forces 14 118 13 [1,3,0,9,11,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step136940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136941⟩, True.intro⟩, True.intro⟩, step136942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136943⟩, step136944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54600 : Forces 14 118 12 [1,3,0,9,11,0,7,5,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94619
  decide +kernel

theorem step136945 : Forces 14 118 14 [1,3,0,9,0,11,7,5,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step136946 : Forces 14 118 14 [1,3,13,9,0,11,7,5,10,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step136947 : Forces 14 118 14 [1,3,0,9,13,11,7,5,10,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step136948 : Forces 14 118 14 [1,3,0,9,0,11,7,5,10,13,0,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step163131 : Forces 14 118 15 [1,3,0,9,0,11,7,5,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163132 : Forces 14 118 15 [1,3,14,9,0,11,7,5,10,0,13,6,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step163133 : Forces 14 118 15 [1,3,0,9,14,11,7,5,10,0,13,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step163134 : Forces 14 118 15 [1,3,0,9,0,11,7,5,10,14,13,6,2] [] Required := by
  refine collision 5 9 9 12 33 ?_
  decide +kernel

theorem step136949 : Forces 14 118 14 [1,3,0,9,0,11,7,5,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step163131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163132⟩, True.intro⟩, step163133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94620 : Forces 14 118 13 [1,3,0,9,0,11,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step136945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136946⟩, True.intro⟩, step136947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136948⟩, step136949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54601 : Forces 14 118 12 [1,3,0,9,0,11,7,5,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94620
  decide +kernel

theorem step54602 : Forces 14 118 12 [1,3,0,9,0,0,7,5,10,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step136950 : Forces 14 118 14 [1,3,0,9,0,0,7,5,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step136951 : Forces 14 118 14 [1,3,13,9,0,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136952 : Forces 14 118 14 [1,3,0,9,13,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step163135 : Forces 14 118 15 [1,3,0,9,0,13,7,5,10,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163136 : Forces 14 118 15 [1,3,14,9,0,13,7,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step181355 : Forces 14 118 17 [1,3,0,9,14,13,7,5,10,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181356 : Forces 14 118 17 [1,3,16,9,14,13,7,5,10,0,11,6,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step181357 : Forces 14 118 17 [1,3,0,9,14,13,7,5,10,16,11,6,2] [] Required := by
  refine collision 5 9 9 13 35 ?_
  decide +kernel

theorem step174714 : Forces 14 118 16 [1,3,0,9,14,13,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step181355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163137 : Forces 14 118 15 [1,3,0,9,14,13,7,5,10,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step174714
  decide +kernel

theorem step163138 : Forces 14 118 15 [1,3,0,9,0,13,7,5,10,14,11,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step136953 : Forces 14 118 14 [1,3,0,9,0,13,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step163135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163136⟩, True.intro⟩, step163137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136954 : Forces 14 118 14 [1,3,0,9,0,0,7,5,10,13,11,6,2] [] Required := by
  refine priced 10003 [(96,p 0x9a6394834618830c2),(605,p 0x9a2394834518828c2),(127,p 0x99e31482c418820c2),(159,p 0x99e294824418820c2),(32,p 0x79a294824418820c2),(255,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step94621 : Forces 14 118 13 [1,3,0,9,0,0,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step136950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136951⟩, True.intro⟩, step136952⟩, step136953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54603 : Forces 14 118 12 [1,3,0,9,0,0,7,5,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step94621
  decide +kernel

theorem step29578 : Forces 14 118 11 [1,3,0,9,0,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54599⟩, True.intro⟩, step54600⟩, step54601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54602⟩, step54603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54604 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54605 : Forces 14 118 12 [1,3,11,9,0,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 10001 [(108,p 0x366ad45ca4a0524e4d11ca40a51852882942),(215,p 0x366ad45ca4a0524e44f18a40a51852882942),(107,p 0x366ad454a4a0524e44f18a40a51852882942),(430,p 0xd9ab51529281293913c62902946),(215,p 0xd9ab51529281293913c52902946),(108,p 0x6cd5a8a94940949c89e2948),(322,p 0x6cb5a8a94940949c89e2948),(323,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step136955 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136956 : Forces 14 118 14 [1,3,13,9,11,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step136957 : Forces 14 118 14 [1,3,0,9,11,13,7,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136958 : Forces 14 118 14 [1,3,0,9,11,0,7,5,13,10,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step163139 : Forces 14 118 15 [1,3,0,9,11,0,7,5,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163140 : Forces 14 118 15 [1,3,14,9,11,0,7,5,0,10,13,6,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step163141 : Forces 14 118 15 [1,3,0,9,11,14,7,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step163142 : Forces 14 118 15 [1,3,0,9,11,0,7,5,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step136959 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step163139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163140⟩, True.intro⟩, True.intro⟩, step163141⟩, True.intro⟩, True.intro⟩, step163142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94622 : Forces 14 118 13 [1,3,0,9,11,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136956⟩, True.intro⟩, True.intro⟩, step136957⟩, True.intro⟩, True.intro⟩, step136958⟩, True.intro⟩, step136959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54606 : Forces 14 118 12 [1,3,0,9,11,0,7,5,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94622
  decide +kernel

theorem step136960 : Forces 14 118 14 [1,3,0,9,0,11,7,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136961 : Forces 14 118 14 [1,3,13,9,0,11,7,5,0,10,0,6,2] [] Required := by
  refine priced 10001 [(238,p 0x1b356a2a525029271293111ca40a51852882942),(952,p 0x1b356a2a525025271e3148),(715,p 0x1b2d6a2a525025271e2948)] ?_
  decide +kernel

theorem step136962 : Forces 14 118 14 [1,3,0,9,13,11,7,5,0,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step136963 : Forces 14 118 14 [1,3,0,9,0,11,7,5,13,10,0,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step136964 : Forces 14 118 14 [1,3,0,9,0,11,7,5,0,10,13,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step94623 : Forces 14 118 13 [1,3,0,9,0,11,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step136960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136961⟩, True.intro⟩, step136962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136963⟩, True.intro⟩, step136964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54607 : Forces 14 118 12 [1,3,0,9,0,11,7,5,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94623
  decide +kernel

theorem step54608 : Forces 14 118 12 [1,3,0,9,0,0,7,5,11,10,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step136965 : Forces 14 118 14 [1,3,0,9,0,0,7,5,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step136966 : Forces 14 118 14 [1,3,13,9,0,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163143 : Forces 14 118 15 [1,3,0,9,13,0,7,5,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163144 : Forces 14 118 15 [1,3,14,9,13,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163145 : Forces 14 118 15 [1,3,0,9,13,14,7,5,0,10,11,6,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step163146 : Forces 14 118 15 [1,3,0,9,13,0,7,5,14,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step136967 : Forces 14 118 14 [1,3,0,9,13,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step163143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163144⟩, True.intro⟩, True.intro⟩, step163145⟩, True.intro⟩, True.intro⟩, step163146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136968 : Forces 14 118 14 [1,3,0,9,0,13,7,5,0,10,11,6,2] [] Required := by
  refine priced 5001 [(111,p 0x6cd4a05a4e29262241482c518828c2),(667,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step136969 : Forces 14 118 14 [1,3,0,9,0,0,7,5,13,10,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x9a239482c518828c2),(94,p 0x89e314824418820c2),(235,p 0x89e294824418820c2),(141,p 0x22394a1c318818c2),(47,p 0x1e314a1c318818c2),(93,p 0x1e294a1c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step94624 : Forces 14 118 13 [1,3,0,9,0,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step136965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136966⟩, True.intro⟩, step136967⟩, step136968⟩, True.intro⟩, True.intro⟩, step136969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54609 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step94624
  decide +kernel

theorem step29579 : Forces 14 118 11 [1,3,0,9,0,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54605⟩, True.intro⟩, step54606⟩, step54607⟩, True.intro⟩, True.intro⟩, step54608⟩, True.intro⟩, step54609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54610 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step54611 : Forces 14 118 12 [1,3,11,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 25 [(3,p 0x36a94940949c89e3148),(1,p 0x2ea92940949c79a2948),(1,p 0x2ea92940949c7962948),(1,p 0x55325281e294a)] ?_
  decide +kernel

theorem step136970 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136971 : Forces 14 118 14 [1,3,13,9,11,0,7,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step136972 : Forces 14 118 14 [1,3,0,9,11,13,7,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step136973 : Forces 14 118 14 [1,3,0,9,11,0,7,5,13,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step163147 : Forces 14 118 15 [1,3,0,9,11,0,7,5,0,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163148 : Forces 14 118 15 [1,3,14,9,11,0,7,5,0,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174715 : Forces 14 118 16 [1,3,0,9,11,14,7,5,0,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step174716 : Forces 14 118 16 [1,3,15,9,11,14,7,5,0,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174717 : Forces 14 118 16 [1,3,0,9,11,14,7,5,15,13,10,6,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step163149 : Forces 14 118 15 [1,3,0,9,11,14,7,5,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step174715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174718 : Forces 14 118 16 [1,3,0,9,11,0,7,5,14,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step174719 : Forces 14 118 16 [1,3,15,9,11,0,7,5,14,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174720 : Forces 14 118 16 [1,3,0,9,11,15,7,5,14,13,10,6,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step163150 : Forces 14 118 15 [1,3,0,9,11,0,7,5,14,13,10,6,2] [] Required := by
  refine splitGap ?_ step174718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174719⟩, True.intro⟩, True.intro⟩, step174720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136974 : Forces 14 118 14 [1,3,0,9,11,0,7,5,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step163147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163148⟩, True.intro⟩, True.intro⟩, step163149⟩, True.intro⟩, True.intro⟩, step163150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94625 : Forces 14 118 13 [1,3,0,9,11,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step136970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136971⟩, True.intro⟩, True.intro⟩, step136972⟩, True.intro⟩, True.intro⟩, step136973⟩, step136974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54612 : Forces 14 118 12 [1,3,0,9,11,0,7,5,0,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step94625
  decide +kernel

theorem step54613 : Forces 14 118 12 [1,3,0,9,0,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step54614 : Forces 14 118 12 [1,3,0,9,0,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step136975 : Forces 14 118 14 [1,3,0,9,0,0,7,5,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step136976 : Forces 14 118 14 [1,3,13,9,0,0,7,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163151 : Forces 14 118 15 [1,3,0,9,13,0,7,5,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163152 : Forces 14 118 15 [1,3,14,9,13,0,7,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step163153 : Forces 14 118 15 [1,3,0,9,13,14,7,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step163154 : Forces 14 118 15 [1,3,0,9,13,0,7,5,14,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136977 : Forces 14 118 14 [1,3,0,9,13,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step163151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163152⟩, True.intro⟩, True.intro⟩, step163153⟩, True.intro⟩, True.intro⟩, step163154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163155 : Forces 14 118 15 [1,3,0,9,0,13,7,5,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step163156 : Forces 14 118 15 [1,3,14,9,0,13,7,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step163157 : Forces 14 118 15 [1,3,0,9,14,13,7,5,0,11,10,6,2] [] Required := by
  refine collision 4 6 9 12 27 ?_
  decide +kernel

theorem step163158 : Forces 14 118 15 [1,3,0,9,0,13,7,5,14,11,10,6,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step136978 : Forces 14 118 14 [1,3,0,9,0,13,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step163155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163156⟩, True.intro⟩, step163157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163158⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136979 : Forces 14 118 14 [1,3,0,9,0,0,7,5,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94626 : Forces 14 118 13 [1,3,0,9,0,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step136975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136976⟩, True.intro⟩, step136977⟩, step136978⟩, True.intro⟩, True.intro⟩, step136979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54615 : Forces 14 118 12 [1,3,0,9,0,0,7,5,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step94626
  decide +kernel

theorem step29580 : Forces 14 118 11 [1,3,0,9,0,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54611⟩, True.intro⟩, step54612⟩, step54613⟩, True.intro⟩, True.intro⟩, step54614⟩, step54615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15920 : Forces 14 118 10 [1,3,0,9,0,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29575⟩, True.intro⟩, step29576⟩, step29577⟩, True.intro⟩, True.intro⟩, step29578⟩, step29579⟩, step29580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29581 : Forces 14 118 11 [1,3,0,0,9,0,7,5,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step29582 : Forces 14 118 11 [1,3,10,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2ea9294863182108)] ?_
  decide +kernel

theorem step54616 : Forces 14 118 12 [1,3,0,10,9,0,7,5,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step54617 : Forces 14 118 12 [1,3,11,10,9,0,7,5,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step54618 : Forces 14 118 12 [1,3,0,10,9,11,7,5,0,0,0,6,2] [] Required := by
  refine priced 10000 [(556,p 0xdb6c96940a49c4a4c2c518828c2),(555,p 0xdb6b94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step136980 : Forces 14 118 14 [1,3,0,10,9,0,7,5,11,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136981 : Forces 14 118 14 [1,3,13,10,9,0,7,5,11,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step136982 : Forces 14 118 14 [1,3,0,10,9,13,7,5,11,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa48b520528e34518828c2),(217,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step136983 : Forces 14 118 14 [1,3,0,10,9,0,7,5,11,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step136984 : Forces 14 118 14 [1,3,0,10,9,0,7,5,11,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94627 : Forces 14 118 13 [1,3,0,10,9,0,7,5,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step136980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136981⟩, True.intro⟩, True.intro⟩, step136982⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136983⟩, step136984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54619 : Forces 14 118 12 [1,3,0,10,9,0,7,5,11,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94627
  decide +kernel

theorem step136985 : Forces 14 118 14 [1,3,0,10,9,0,7,5,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136986 : Forces 14 118 14 [1,3,13,10,9,0,7,5,0,11,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step136987 : Forces 14 118 14 [1,3,0,10,9,13,7,5,0,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step136988 : Forces 14 118 14 [1,3,0,10,9,0,7,5,13,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step136989 : Forces 14 118 14 [1,3,0,10,9,0,7,5,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step94628 : Forces 14 118 13 [1,3,0,10,9,0,7,5,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step136985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136986⟩, True.intro⟩, True.intro⟩, step136987⟩, True.intro⟩, True.intro⟩, step136988⟩, True.intro⟩, step136989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54620 : Forces 14 118 12 [1,3,0,10,9,0,7,5,0,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94628
  decide +kernel

theorem step54621 : Forces 14 118 12 [1,3,0,10,9,0,7,5,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step29583 : Forces 14 118 11 [1,3,0,10,9,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step54616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54617⟩, True.intro⟩, True.intro⟩, step54618⟩, True.intro⟩, True.intro⟩, step54619⟩, step54620⟩, step54621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29584 : Forces 14 118 11 [1,3,0,0,9,10,7,5,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step54622 : Forces 14 118 12 [1,3,0,0,9,0,7,5,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step54623 : Forces 14 118 12 [1,3,11,0,9,0,7,5,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step136990 : Forces 14 118 14 [1,3,0,11,9,0,7,5,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step136991 : Forces 14 118 14 [1,3,13,11,9,0,7,5,10,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x36d96a48a520528e4c83143188),(1,p 0x6d529491e318a),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step136992 : Forces 14 118 14 [1,3,0,11,9,13,7,5,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step136993 : Forces 14 118 14 [1,3,0,11,9,0,7,5,10,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step163159 : Forces 14 118 15 [1,3,0,11,9,0,7,5,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163160 : Forces 14 118 15 [1,3,14,11,9,0,7,5,10,0,13,6,2] [] Required := by
  refine priced 1 [(1,p 0xa528318c)] ?_
  decide +kernel

theorem step163161 : Forces 14 118 15 [1,3,0,11,9,14,7,5,10,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step163162 : Forces 14 118 15 [1,3,0,11,9,0,7,5,10,14,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136994 : Forces 14 118 14 [1,3,0,11,9,0,7,5,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step163159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163160⟩, True.intro⟩, True.intro⟩, step163161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94629 : Forces 14 118 13 [1,3,0,11,9,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step136990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136991⟩, True.intro⟩, True.intro⟩, step136992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136993⟩, step136994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54624 : Forces 14 118 12 [1,3,0,11,9,0,7,5,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94629
  decide +kernel

theorem step54625 : Forces 14 118 12 [1,3,0,0,9,11,7,5,10,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step54626 : Forces 14 118 12 [1,3,0,0,9,0,7,5,10,11,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step136995 : Forces 14 118 14 [1,3,0,0,9,0,7,5,10,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step136996 : Forces 14 118 14 [1,3,13,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136997 : Forces 14 118 14 [1,3,0,13,9,0,7,5,10,0,11,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step136998 : Forces 14 118 14 [1,3,0,0,9,13,7,5,10,0,11,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step136999 : Forces 14 118 14 [1,3,0,0,9,0,7,5,10,13,11,6,2] [] Required := by
  refine priced 10002 [(96,p 0x992628f34618830c2),(605,p 0x990628f34518828c2),(127,p 0x98e628d2c418820c2),(159,p 0x98e628b24418820c2),(32,p 0x78c628b24418820c2),(255,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step94630 : Forces 14 118 13 [1,3,0,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine splitGap ?_ step136995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136996⟩, step136997⟩, True.intro⟩, step136998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54627 : Forces 14 118 12 [1,3,0,0,9,0,7,5,10,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step94630
  decide +kernel

theorem step29585 : Forces 14 118 11 [1,3,0,0,9,0,7,5,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step54622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54623⟩, step54624⟩, True.intro⟩, step54625⟩, True.intro⟩, True.intro⟩, True.intro⟩, step54626⟩, step54627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54628 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54629 : Forces 14 118 12 [1,3,11,0,9,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step137000 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137001 : Forces 14 118 14 [1,3,13,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step137002 : Forces 14 118 14 [1,3,0,11,9,13,7,5,0,10,0,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137003 : Forces 14 118 14 [1,3,0,11,9,0,7,5,13,10,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step163163 : Forces 14 118 15 [1,3,0,11,9,0,7,5,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163164 : Forces 14 118 15 [1,3,14,11,9,0,7,5,0,10,13,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step163165 : Forces 14 118 15 [1,3,0,11,9,14,7,5,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step163166 : Forces 14 118 15 [1,3,0,11,9,0,7,5,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step137004 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step163163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163164⟩, True.intro⟩, True.intro⟩, step163165⟩, True.intro⟩, True.intro⟩, step163166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94631 : Forces 14 118 13 [1,3,0,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step137000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137001⟩, True.intro⟩, True.intro⟩, step137002⟩, True.intro⟩, True.intro⟩, step137003⟩, True.intro⟩, step137004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54630 : Forces 14 118 12 [1,3,0,11,9,0,7,5,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94631
  decide +kernel

theorem step137005 : Forces 14 118 14 [1,3,0,0,9,11,7,5,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step137006 : Forces 14 118 14 [1,3,13,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0xd9ab515292814938949868a41842082102),(834,p 0x6cd5a8a94940949c58841842082102)] ?_
  decide +kernel

theorem step137007 : Forces 14 118 14 [1,3,0,13,9,11,7,5,0,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step137008 : Forces 14 118 14 [1,3,0,0,9,11,7,5,13,10,0,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step137009 : Forces 14 118 14 [1,3,0,0,9,11,7,5,0,10,13,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step94632 : Forces 14 118 13 [1,3,0,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step137005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137006⟩, step137007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137008⟩, True.intro⟩, step137009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54631 : Forces 14 118 12 [1,3,0,0,9,11,7,5,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94632
  decide +kernel

theorem step137010 : Forces 14 118 14 [1,3,0,0,9,0,7,5,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step137011 : Forces 14 118 14 [1,3,13,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step137012 : Forces 14 118 14 [1,3,0,13,9,0,7,5,11,10,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step137013 : Forces 14 118 14 [1,3,0,0,9,13,7,5,11,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xd9ab50d24418820c2)] ?_
  decide +kernel

theorem step137014 : Forces 14 118 14 [1,3,0,0,9,0,7,5,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step94633 : Forces 14 118 13 [1,3,0,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step137010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137011⟩, step137012⟩, True.intro⟩, step137013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54632 : Forces 14 118 12 [1,3,0,0,9,0,7,5,11,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step94633
  decide +kernel

theorem step137015 : Forces 14 118 14 [1,3,0,0,9,0,7,5,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step137016 : Forces 14 118 14 [1,3,13,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step163167 : Forces 14 118 15 [1,3,0,13,9,0,7,5,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163168 : Forces 14 118 15 [1,3,14,13,9,0,7,5,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step163169 : Forces 14 118 15 [1,3,0,13,9,14,7,5,0,10,11,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step163170 : Forces 14 118 15 [1,3,0,13,9,0,7,5,14,10,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step137017 : Forces 14 118 14 [1,3,0,13,9,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step163167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163168⟩, True.intro⟩, True.intro⟩, step163169⟩, True.intro⟩, True.intro⟩, step163170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137018 : Forces 14 118 14 [1,3,0,0,9,13,7,5,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137019 : Forces 14 118 14 [1,3,0,0,9,0,7,5,13,10,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step94634 : Forces 14 118 13 [1,3,0,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step137015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137016⟩, step137017⟩, True.intro⟩, step137018⟩, True.intro⟩, True.intro⟩, step137019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54633 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step94634
  decide +kernel

theorem step29586 : Forces 14 118 11 [1,3,0,0,9,0,7,5,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step54628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54629⟩, step54630⟩, True.intro⟩, step54631⟩, True.intro⟩, True.intro⟩, step54632⟩, True.intro⟩, step54633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54634 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step54635 : Forces 14 118 12 [1,3,11,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a99294063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step137020 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step137021 : Forces 14 118 14 [1,3,13,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step137022 : Forces 14 118 14 [1,3,0,11,9,13,7,5,0,0,10,6,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137023 : Forces 14 118 14 [1,3,0,11,9,0,7,5,13,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step163171 : Forces 14 118 15 [1,3,0,11,9,0,7,5,0,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163172 : Forces 14 118 15 [1,3,14,11,9,0,7,5,0,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step163173 : Forces 14 118 15 [1,3,0,11,9,14,7,5,0,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step174721 : Forces 14 118 16 [1,3,0,11,9,0,7,5,14,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step174722 : Forces 14 118 16 [1,3,15,11,9,0,7,5,14,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174723 : Forces 14 118 16 [1,3,0,11,9,15,7,5,14,13,10,6,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step163174 : Forces 14 118 15 [1,3,0,11,9,0,7,5,14,13,10,6,2] [] Required := by
  refine splitGap ?_ step174721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174722⟩, True.intro⟩, True.intro⟩, step174723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137024 : Forces 14 118 14 [1,3,0,11,9,0,7,5,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step163171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163172⟩, True.intro⟩, True.intro⟩, step163173⟩, True.intro⟩, True.intro⟩, step163174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94635 : Forces 14 118 13 [1,3,0,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step137020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137021⟩, True.intro⟩, True.intro⟩, step137022⟩, True.intro⟩, True.intro⟩, step137023⟩, step137024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54636 : Forces 14 118 12 [1,3,0,11,9,0,7,5,0,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step94635
  decide +kernel

theorem step54637 : Forces 14 118 12 [1,3,0,0,9,11,7,5,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step54638 : Forces 14 118 12 [1,3,0,0,9,0,7,5,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step137025 : Forces 14 118 14 [1,3,0,0,9,0,7,5,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step137026 : Forces 14 118 14 [1,3,13,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step163175 : Forces 14 118 15 [1,3,0,13,9,0,7,5,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step163176 : Forces 14 118 15 [1,3,14,13,9,0,7,5,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step163177 : Forces 14 118 15 [1,3,0,13,9,14,7,5,0,11,10,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step163178 : Forces 14 118 15 [1,3,0,13,9,0,7,5,14,11,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step137027 : Forces 14 118 14 [1,3,0,13,9,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step163175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163176⟩, True.intro⟩, True.intro⟩, step163177⟩, True.intro⟩, True.intro⟩, step163178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137028 : Forces 14 118 14 [1,3,0,0,9,13,7,5,0,11,10,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137029 : Forces 14 118 14 [1,3,0,0,9,0,7,5,13,11,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step94636 : Forces 14 118 13 [1,3,0,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step137025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137026⟩, step137027⟩, True.intro⟩, step137028⟩, True.intro⟩, True.intro⟩, step137029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54639 : Forces 14 118 12 [1,3,0,0,9,0,7,5,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step94636
  decide +kernel

theorem step29587 : Forces 14 118 11 [1,3,0,0,9,0,7,5,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step54634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step54635⟩, step54636⟩, True.intro⟩, step54637⟩, True.intro⟩, True.intro⟩, step54638⟩, step54639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15921 : Forces 14 118 10 [1,3,0,0,9,0,7,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step29581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29582⟩, step29583⟩, True.intro⟩, step29584⟩, True.intro⟩, True.intro⟩, step29585⟩, step29586⟩, step29587⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21233 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step21234 : Forces 14 118 10 [1,7,9,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(303,p 0xdb6a94940a49c9a268a41842082102),(152,p 0xdb6a94940a49c8a258a41842082102),(757,p 0xdb6a94940a49c89e58a41842082102),(152,p 0xdb6a94940949c89e58a41842082102),(454,p 0x36aa64a502527226962106),(152,p 0x6d54c94a07962108),(909,p 0x294a)] ?_
  decide +kernel

theorem step75445 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75446 : Forces 14 118 12 [1,7,11,9,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4d11ca40a51852882942),(869,p 0x1b6d529281293913c52902946),(435,p 0xdaea92940949c89a2948)] ?_
  decide +kernel

theorem step123072 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123073 : Forces 14 118 13 [1,7,12,9,11,0,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step123074 : Forces 14 118 13 [1,7,0,9,11,12,4,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(435,p 0xdb6b94940a49c4a4c2c518828c2),(435,p 0xdb6b94940a49c4a4c2c418820c2),(434,p 0xdb6a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step155716 : Forces 14 118 14 [1,7,0,9,11,0,4,6,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155717 : Forces 14 118 14 [1,7,13,9,11,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step155718 : Forces 14 118 14 [1,7,0,9,11,13,4,6,12,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step155719 : Forces 14 118 14 [1,7,0,9,11,0,4,6,12,13,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step155720 : Forces 14 118 14 [1,7,0,9,11,0,4,6,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step123075 : Forces 14 118 13 [1,7,0,9,11,0,4,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step155716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155717⟩, True.intro⟩, True.intro⟩, step155718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155719⟩, step155720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155721 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155722 : Forces 14 118 14 [1,7,13,9,11,0,4,6,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155723 : Forces 14 118 14 [1,7,0,9,11,13,4,6,0,12,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155724 : Forces 14 118 14 [1,7,0,9,11,0,4,6,13,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171288 : Forces 14 118 15 [1,7,0,9,11,0,4,6,0,12,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171289 : Forces 14 118 15 [1,7,14,9,11,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step171290 : Forces 14 118 15 [1,7,0,9,11,14,4,6,0,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171291 : Forces 14 118 15 [1,7,0,9,11,0,4,6,14,12,13,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step155725 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,12,13,3,2] [] Required := by
  refine splitGap ?_ step171288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171289⟩, True.intro⟩, True.intro⟩, step171290⟩, True.intro⟩, True.intro⟩, step171291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123076 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step155721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155722⟩, True.intro⟩, True.intro⟩, step155723⟩, True.intro⟩, True.intro⟩, step155724⟩, True.intro⟩, step155725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155726 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155727 : Forces 14 118 14 [1,7,13,9,11,0,4,6,0,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155728 : Forces 14 118 14 [1,7,0,9,11,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step171292 : Forces 14 118 15 [1,7,0,9,11,0,4,6,13,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171293 : Forces 14 118 15 [1,7,14,9,11,0,4,6,13,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step171294 : Forces 14 118 15 [1,7,0,9,11,14,4,6,13,0,12,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step171295 : Forces 14 118 15 [1,7,0,9,11,0,4,6,13,14,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step155729 : Forces 14 118 14 [1,7,0,9,11,0,4,6,13,0,12,3,2] [] Required := by
  refine splitGap ?_ step171292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171293⟩, True.intro⟩, True.intro⟩, step171294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171296 : Forces 14 118 15 [1,7,0,9,11,0,4,6,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171297 : Forces 14 118 15 [1,7,14,9,11,0,4,6,0,13,12,3,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step171298 : Forces 14 118 15 [1,7,0,9,11,14,4,6,0,13,12,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step171299 : Forces 14 118 15 [1,7,0,9,11,0,4,6,14,13,12,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step155730 : Forces 14 118 14 [1,7,0,9,11,0,4,6,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171297⟩, True.intro⟩, True.intro⟩, step171298⟩, True.intro⟩, True.intro⟩, step171299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123077 : Forces 14 118 13 [1,7,0,9,11,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155727⟩, True.intro⟩, True.intro⟩, step155728⟩, True.intro⟩, True.intro⟩, step155729⟩, step155730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75447 : Forces 14 118 12 [1,7,0,9,11,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123073⟩, True.intro⟩, True.intro⟩, step123074⟩, True.intro⟩, True.intro⟩, step123075⟩, step123076⟩, step123077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75448 : Forces 14 118 12 [1,7,0,9,0,11,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(162,p 0x6db5ca4a0524e25262239482c418820c2),(433,p 0x6db5ca4a0524e252622394824418820c2),(162,p 0x6db54a4a04a4e252622394824418820c2),(648,p 0x36daa525025271e314824418820c2),(54,p 0x36aaa4a5025271e294824418820c2),(271,p 0x36aa64a5025271e294824318818c2)] ?_
  decide +kernel

theorem step123078 : Forces 14 118 13 [1,7,0,9,0,0,4,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step123079 : Forces 14 118 13 [1,7,12,9,0,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step123080 : Forces 14 118 13 [1,7,0,9,12,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step123081 : Forces 14 118 13 [1,7,0,9,0,12,4,6,11,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x1b6ca524529029472239482c418820c2),(1,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step123082 : Forces 14 118 13 [1,7,0,9,0,0,4,6,11,12,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x366ad435691ab40d59caa641483c518828c2),(518,p 0xd9ab50d5a49a239482c518828c2),(344,p 0x6cd5a899e31482c418820c2),(173,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step123083 : Forces 14 118 13 [1,7,0,9,0,0,4,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step75449 : Forces 14 118 12 [1,7,0,9,0,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123079⟩, True.intro⟩, step123080⟩, step123081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123082⟩, step123083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123084 : Forces 14 118 13 [1,7,0,9,0,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step123085 : Forces 14 118 13 [1,7,12,9,0,0,4,6,0,11,0,3,2] [] Required := by
  refine priced 10000 [(345,p 0x366ad45ca4a0524e4d11ca40a51852882942),(1034,p 0xd9ab51529281293913c52902946),(345,p 0x6cb5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step155731 : Forces 14 118 14 [1,7,0,9,12,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155732 : Forces 14 118 14 [1,7,13,9,12,0,4,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step155733 : Forces 14 118 14 [1,7,0,9,12,13,4,6,0,11,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155734 : Forces 14 118 14 [1,7,0,9,12,0,4,6,13,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171300 : Forces 14 118 15 [1,7,0,9,12,0,4,6,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171301 : Forces 14 118 15 [1,7,14,9,12,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step171302 : Forces 14 118 15 [1,7,0,9,12,14,4,6,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171303 : Forces 14 118 15 [1,7,0,9,12,0,4,6,14,11,13,3,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step155735 : Forces 14 118 14 [1,7,0,9,12,0,4,6,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171301⟩, True.intro⟩, True.intro⟩, step171302⟩, True.intro⟩, True.intro⟩, step171303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123086 : Forces 14 118 13 [1,7,0,9,12,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155732⟩, True.intro⟩, True.intro⟩, step155733⟩, True.intro⟩, True.intro⟩, step155734⟩, True.intro⟩, step155735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123087 : Forces 14 118 13 [1,7,0,9,0,12,4,6,0,11,0,3,2] [] Required := by
  refine priced 9997 [(192,p 0x366ad46cb4a0524e25262239482c418820c2),(577,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step123088 : Forces 14 118 13 [1,7,0,9,0,0,4,6,12,11,0,3,2] [] Required := by
  refine priced 10000 [(172,p 0x366ad435691ab40d59caa641483c518828c2),(518,p 0xd9ab50d5a49a239482c518828c2),(344,p 0x6cd5a899e31482c418820c2),(173,p 0x6cb5a8896294824418820c2)] ?_
  decide +kernel

theorem step123089 : Forces 14 118 13 [1,7,0,9,0,0,4,6,0,11,12,3,2] [] Required := by
  refine priced 10000 [(128,p 0xd9a940d49caa6414834518828c2),(1026,p 0xa94940949c89e294824418820c2),(641,p 0xa92940949c89e294824318818c2)] ?_
  decide +kernel

theorem step75450 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123085⟩, True.intro⟩, step123086⟩, step123087⟩, True.intro⟩, True.intro⟩, step123088⟩, True.intro⟩, step123089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75451 : Forces 14 118 12 [1,7,0,9,0,0,4,6,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step39496 : Forces 14 118 11 [1,7,0,9,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75446⟩, True.intro⟩, step75447⟩, step75448⟩, True.intro⟩, True.intro⟩, step75449⟩, step75450⟩, step75451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21235 : Forces 14 118 10 [1,7,0,9,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step39496
  decide +kernel

theorem step75452 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123090 : Forces 14 118 13 [1,7,11,0,9,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step123091 : Forces 14 118 13 [1,7,11,12,9,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step123092 : Forces 14 118 13 [1,7,11,0,9,12,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x1b6d5292814938949868a41842082102),(477,p 0xdb6a94940949c68841842082102),(476,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step123093 : Forces 14 118 13 [1,7,11,0,9,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step123094 : Forces 14 118 13 [1,7,11,0,9,0,4,6,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step123095 : Forces 14 118 13 [1,7,11,0,9,0,4,6,0,0,12,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b54a4a04a4e44731458a41842082102),(1428,p 0x2a99294073182108)] ?_
  decide +kernel

theorem step75453 : Forces 14 118 12 [1,7,11,0,9,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123091⟩, True.intro⟩, step123092⟩, True.intro⟩, True.intro⟩, step123093⟩, step123094⟩, step123095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123096 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123097 : Forces 14 118 13 [1,7,12,11,9,0,4,6,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step123098 : Forces 14 118 13 [1,7,0,11,9,12,4,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(435,p 0xdb6b94940a49c4a4c2c518828c2),(435,p 0xdb6b94940a49c4a4c2c418820c2),(434,p 0xdb6a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step155736 : Forces 14 118 14 [1,7,0,11,9,0,4,6,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155737 : Forces 14 118 14 [1,7,13,11,9,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155738 : Forces 14 118 14 [1,7,0,11,9,13,4,6,12,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step155739 : Forces 14 118 14 [1,7,0,11,9,0,4,6,12,13,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step155740 : Forces 14 118 14 [1,7,0,11,9,0,4,6,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step123099 : Forces 14 118 13 [1,7,0,11,9,0,4,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step155736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155737⟩, True.intro⟩, True.intro⟩, step155738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155739⟩, step155740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155741 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155742 : Forces 14 118 14 [1,7,13,11,9,0,4,6,0,12,0,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155743 : Forces 14 118 14 [1,7,0,11,9,13,4,6,0,12,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155744 : Forces 14 118 14 [1,7,0,11,9,0,4,6,13,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171304 : Forces 14 118 15 [1,7,0,11,9,0,4,6,0,12,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171305 : Forces 14 118 15 [1,7,14,11,9,0,4,6,0,12,13,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171306 : Forces 14 118 15 [1,7,0,11,9,14,4,6,0,12,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171307 : Forces 14 118 15 [1,7,0,11,9,0,4,6,14,12,13,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step155745 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,12,13,3,2] [] Required := by
  refine splitGap ?_ step171304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171305⟩, True.intro⟩, True.intro⟩, step171306⟩, True.intro⟩, True.intro⟩, step171307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123100 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step155741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155742⟩, True.intro⟩, True.intro⟩, step155743⟩, True.intro⟩, True.intro⟩, step155744⟩, True.intro⟩, step155745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155746 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155747 : Forces 14 118 14 [1,7,13,11,9,0,4,6,0,0,12,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155748 : Forces 14 118 14 [1,7,0,11,9,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step171308 : Forces 14 118 15 [1,7,0,11,9,0,4,6,13,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step184281 : Forces 14 118 17 [1,7,14,11,9,0,4,6,13,0,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c99062873103186),(2,p 0x6ca52452904473143188),(2,p 0x294a1e318a)] ?_
  decide +kernel

theorem step184282 : Forces 14 118 17 [1,7,14,11,9,16,4,6,13,0,12,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step184283 : Forces 14 118 17 [1,7,14,11,9,0,4,6,13,16,12,3,2] [] Required := by
  refine collision 0 4 9 13 33 ?_
  decide +kernel

theorem step179596 : Forces 14 118 16 [1,7,14,11,9,0,4,6,13,0,12,3,2] [] Required := by
  refine splitGap ?_ step184281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171309 : Forces 14 118 15 [1,7,14,11,9,0,4,6,13,0,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179596
  decide +kernel

theorem step171310 : Forces 14 118 15 [1,7,0,11,9,14,4,6,13,0,12,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step171311 : Forces 14 118 15 [1,7,0,11,9,0,4,6,13,14,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step155749 : Forces 14 118 14 [1,7,0,11,9,0,4,6,13,0,12,3,2] [] Required := by
  refine splitGap ?_ step171308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171309⟩, True.intro⟩, True.intro⟩, step171310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171312 : Forces 14 118 15 [1,7,0,11,9,0,4,6,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171313 : Forces 14 118 15 [1,7,14,11,9,0,4,6,0,13,12,3,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step171314 : Forces 14 118 15 [1,7,0,11,9,14,4,6,0,13,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a04a4e24318818c2)] ?_
  decide +kernel

theorem step171315 : Forces 14 118 15 [1,7,0,11,9,0,4,6,14,13,12,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step155750 : Forces 14 118 14 [1,7,0,11,9,0,4,6,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171313⟩, True.intro⟩, True.intro⟩, step171314⟩, True.intro⟩, True.intro⟩, step171315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123101 : Forces 14 118 13 [1,7,0,11,9,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155747⟩, True.intro⟩, True.intro⟩, step155748⟩, True.intro⟩, True.intro⟩, step155749⟩, step155750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75454 : Forces 14 118 12 [1,7,0,11,9,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123097⟩, True.intro⟩, True.intro⟩, step123098⟩, True.intro⟩, True.intro⟩, step123099⟩, step123100⟩, step123101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75455 : Forces 14 118 12 [1,7,0,0,9,11,4,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(149,p 0x6db6cd4a06a4e292614929344718838c2),(1045,p 0x1b6d5292812938d24418820c2),(448,p 0x1b555252812938b1c318818c2)] ?_
  decide +kernel

theorem step123102 : Forces 14 118 13 [1,7,0,0,9,0,4,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step155751 : Forces 14 118 14 [1,7,12,0,9,0,4,6,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step171316 : Forces 14 118 15 [1,7,12,13,9,0,4,6,11,0,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step171317 : Forces 14 118 15 [1,7,12,13,9,14,4,6,11,0,0,3,2] [] Required := by
  refine collision 0 4 4 8 33 ?_
  decide +kernel

theorem step171318 : Forces 14 118 15 [1,7,12,13,9,0,4,6,11,14,0,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step171319 : Forces 14 118 15 [1,7,12,13,9,0,4,6,11,0,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155752 : Forces 14 118 14 [1,7,12,13,9,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step171316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171318⟩, step171319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155753 : Forces 14 118 14 [1,7,12,0,9,13,4,6,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step171320 : Forces 14 118 15 [1,7,12,0,9,0,4,6,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171321 : Forces 14 118 15 [1,7,12,14,9,0,4,6,11,13,0,3,2] [] Required := by
  refine collision 0 4 6 10 34 ?_
  decide +kernel

theorem step171322 : Forces 14 118 15 [1,7,12,0,9,14,4,6,11,13,0,3,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step171323 : Forces 14 118 15 [1,7,12,0,9,0,4,6,11,13,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155754 : Forces 14 118 14 [1,7,12,0,9,0,4,6,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step171320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171321⟩, True.intro⟩, step171322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155755 : Forces 14 118 14 [1,7,12,0,9,0,4,6,11,0,13,3,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4873182908)] ?_
  decide +kernel

theorem step123103 : Forces 14 118 13 [1,7,12,0,9,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step155751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155752⟩, True.intro⟩, step155753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155754⟩, step155755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123104 : Forces 14 118 13 [1,7,0,12,9,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step123105 : Forces 14 118 13 [1,7,0,0,9,12,4,6,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step123106 : Forces 14 118 13 [1,7,0,0,9,0,4,6,11,12,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step123107 : Forces 14 118 13 [1,7,0,0,9,0,4,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step75456 : Forces 14 118 12 [1,7,0,0,9,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123103⟩, step123104⟩, True.intro⟩, step123105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123106⟩, step123107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123108 : Forces 14 118 13 [1,7,0,0,9,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123109 : Forces 14 118 13 [1,7,12,0,9,0,4,6,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step155756 : Forces 14 118 14 [1,7,0,12,9,0,4,6,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155757 : Forces 14 118 14 [1,7,13,12,9,0,4,6,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step155758 : Forces 14 118 14 [1,7,0,12,9,13,4,6,0,11,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155759 : Forces 14 118 14 [1,7,0,12,9,0,4,6,13,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171324 : Forces 14 118 15 [1,7,0,12,9,0,4,6,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171325 : Forces 14 118 15 [1,7,14,12,9,0,4,6,0,11,13,3,2] [] Required := by
  refine collision 1 3 3 5 21 ?_
  decide +kernel

theorem step171326 : Forces 14 118 15 [1,7,0,12,9,14,4,6,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171327 : Forces 14 118 15 [1,7,0,12,9,0,4,6,14,11,13,3,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step155760 : Forces 14 118 14 [1,7,0,12,9,0,4,6,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171325⟩, True.intro⟩, True.intro⟩, step171326⟩, True.intro⟩, True.intro⟩, step171327⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123110 : Forces 14 118 13 [1,7,0,12,9,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155757⟩, True.intro⟩, True.intro⟩, step155758⟩, True.intro⟩, True.intro⟩, step155759⟩, True.intro⟩, step155760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123111 : Forces 14 118 13 [1,7,0,0,9,12,4,6,0,11,0,3,2] [] Required := by
  refine priced 9998 [(196,p 0x366ad46cd4a06a4e312614929344718838c2),(131,p 0xd9ab515292814938d24418820c2),(849,p 0xd9ab515292812938d24418820c2),(131,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step123112 : Forces 14 118 13 [1,7,0,0,9,0,4,6,12,11,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step155761 : Forces 14 118 14 [1,7,0,0,9,0,4,6,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step155762 : Forces 14 118 14 [1,7,13,0,9,0,4,6,0,11,12,3,2] [] Required := by
  refine priced 5 [(1,p 0x1529281293911cc5162106)] ?_
  decide +kernel

theorem step171328 : Forces 14 118 15 [1,7,0,13,9,0,4,6,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171329 : Forces 14 118 15 [1,7,14,13,9,0,4,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 3 5 22 ?_
  decide +kernel

theorem step171330 : Forces 14 118 15 [1,7,0,13,9,14,4,6,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step171331 : Forces 14 118 15 [1,7,0,13,9,0,4,6,14,11,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step155763 : Forces 14 118 14 [1,7,0,13,9,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171329⟩, True.intro⟩, True.intro⟩, step171330⟩, True.intro⟩, True.intro⟩, step171331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155764 : Forces 14 118 14 [1,7,0,0,9,13,4,6,0,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155765 : Forces 14 118 14 [1,7,0,0,9,0,4,6,13,11,12,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step123113 : Forces 14 118 13 [1,7,0,0,9,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step155761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155762⟩, step155763⟩, True.intro⟩, step155764⟩, True.intro⟩, True.intro⟩, step155765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75457 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123109⟩, step123110⟩, True.intro⟩, step123111⟩, True.intro⟩, True.intro⟩, step123112⟩, True.intro⟩, step123113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75458 : Forces 14 118 12 [1,7,0,0,9,0,4,6,0,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step39497 : Forces 14 118 11 [1,7,0,0,9,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75453⟩, step75454⟩, True.intro⟩, step75455⟩, True.intro⟩, True.intro⟩, step75456⟩, step75457⟩, step75458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21236 : Forces 14 118 10 [1,7,0,0,9,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step39497
  decide +kernel

theorem step21237 : Forces 14 118 10 [1,7,0,0,0,9,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(244,p 0xdb6b94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44f2c418820c2),(244,p 0xdb6a94940a49c4a4c44d24418820c2),(488,p 0x6db54a4a04a4e3cd24418820c2),(487,p 0x6d75494a04a4e3cb24318818c2),(244,p 0x195494a459218c6)] ?_
  decide +kernel

theorem step21238 : Forces 14 118 10 [1,7,0,0,0,0,4,6,9,0,0,3,2] [] Required := by
  refine priced 10003 [(192,p 0xdb66a9235481aa39555344718838c2),(257,p 0xdb66a9235481aa3954d134518828c2),(149,p 0x36a94a4913cb24318818c2),(940,p 0x36a94a48f2cb24318818c2),(150,p 0x294a)] ?_
  decide +kernel

theorem step21239 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,9,0,3,2] [] Required := by
  refine priced 10004 [(78,p 0xd9ab51b35281a93954d134518828c2),(387,p 0xd9ab515292814939144d2c418820c2),(465,p 0xd9ab515292814939144b2c418820c2),(388,p 0xd9ab515292814939144b24418820c2),(232,p 0xd9ab51529281293913cb24318818c2),(621,p 0x162108)] ?_
  decide +kernel

theorem step21240 : Forces 14 118 10 [1,7,0,0,0,0,4,6,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x1525291a59218c6)] ?_
  decide +kernel

theorem step11336 : Forces 14 118 9 [1,7,0,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21234⟩, step21235⟩, step21236⟩, step21237⟩, True.intro⟩, True.intro⟩, step21238⟩, step21239⟩, step21240⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4802 : Forces 14 118 8 [1,7,0,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step11336
  decide +kernel

theorem step4803 : Forces 14 118 8 [1,0,7,0,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(102,p 0x1b6db31281493934cf1883162882),(102,p 0x1b6d7292814939344d1483162882),(204,p 0x1b6d7292814939344b1483122082),(816,p 0x1b6d5292812939144b1483122082),(103,p 0x1b6d529281293913cb1483122082),(408,p 0x1b555252812938f34b10830e1882)] ?_
  decide +kernel

end Pure14L118

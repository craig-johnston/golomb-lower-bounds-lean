import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11337 : Forces 14 118 9 [1,0,0,7,0,0,4,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d281493934472906962882),(2,p 0x1b6d529281293913c62904922082),(2,p 0x36aa64a503c629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75459 : Forces 14 118 12 [1,8,0,7,0,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step75460 : Forces 14 118 12 [1,8,11,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0x6db5ca4a0524e4d11ca40a51852882942),(869,p 0x1b6d529281293913c52902946),(435,p 0xdaea92940949c89a2948)] ?_
  decide +kernel

theorem step123114 : Forces 14 118 13 [1,8,0,7,11,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123115 : Forces 14 118 13 [1,8,12,7,11,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step123116 : Forces 14 118 13 [1,8,0,7,11,12,4,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123117 : Forces 14 118 13 [1,8,0,7,11,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step123118 : Forces 14 118 13 [1,8,0,7,11,0,4,6,0,12,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0524e4c831441882c518828c2),(1,p 0x366ad454a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step155766 : Forces 14 118 14 [1,8,0,7,11,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155767 : Forces 14 118 14 [1,8,13,7,11,0,4,6,0,0,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step155768 : Forces 14 118 14 [1,8,0,7,11,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155769 : Forces 14 118 14 [1,8,0,7,11,0,4,6,13,0,12,3,2] [] Required := by
  refine priced 10001 [(758,p 0xd9aa48b520528e4c831441882c518828c2),(151,p 0xd96a48a520528e4c831441882c518828c2),(455,p 0xa528398c24318818c2)] ?_
  decide +kernel

theorem step155770 : Forces 14 118 14 [1,8,0,7,11,0,4,6,0,13,12,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step123119 : Forces 14 118 13 [1,8,0,7,11,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155767⟩, True.intro⟩, True.intro⟩, step155768⟩, True.intro⟩, True.intro⟩, step155769⟩, step155770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75461 : Forces 14 118 12 [1,8,0,7,11,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123115⟩, True.intro⟩, True.intro⟩, step123116⟩, True.intro⟩, True.intro⟩, step123117⟩, step123118⟩, step123119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75462 : Forces 14 118 12 [1,8,0,7,0,11,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(162,p 0x6db5ca4a0524e25262239482c418820c2),(433,p 0x6db5ca4a0524e252622394824418820c2),(162,p 0x6db54a4a04a4e252622394824418820c2),(648,p 0x36daa525025271e314824418820c2),(54,p 0x36aaa4a5025271e294824418820c2),(271,p 0x36aa64a5025271e294824318818c2)] ?_
  decide +kernel

theorem step75463 : Forces 14 118 12 [1,8,0,7,0,0,4,6,11,0,0,3,2] [] Required := by
  refine priced 9997 [(263,p 0x6db35491aa40d51caa641483c518828c2),(395,p 0x6db314914a40a51c9a239482c518828c2),(131,p 0x6db2d4914a40a51c9a239482c418820c2),(264,p 0x1b54a524896294824318818c2),(394,p 0x6ca528796294824318818c2)] ?_
  decide +kernel

theorem step75464 : Forces 14 118 12 [1,8,0,7,0,0,4,6,0,11,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8d96940a49c9a241482c518828c2),(454,p 0x6cd5a8a94940a49c89e31482c418820c2),(455,p 0x6cd5a8a94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step123120 : Forces 14 118 13 [1,8,0,7,0,0,4,6,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step123121 : Forces 14 118 13 [1,8,12,7,0,0,4,6,0,0,11,3,2] [] Required := by
  refine priced 10001 [(1429,p 0x65525281293913c52902946),(1428,p 0x2a992940949c7962948)] ?_
  decide +kernel

theorem step155771 : Forces 14 118 14 [1,8,0,7,12,0,4,6,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155772 : Forces 14 118 14 [1,8,13,7,12,0,4,6,0,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0x1b54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step155773 : Forces 14 118 14 [1,8,0,7,12,13,4,6,0,0,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step155774 : Forces 14 118 14 [1,8,0,7,12,0,4,6,13,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step155775 : Forces 14 118 14 [1,8,0,7,12,0,4,6,0,13,11,3,2] [] Required := by
  refine priced 16 [(1,p 0x6cb4a0524e4c831441882c518828c2),(1,p 0x54a4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step123122 : Forces 14 118 13 [1,8,0,7,12,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step155771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155772⟩, True.intro⟩, True.intro⟩, step155773⟩, True.intro⟩, True.intro⟩, step155774⟩, step155775⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123123 : Forces 14 118 13 [1,8,0,7,0,12,4,6,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123124 : Forces 14 118 13 [1,8,0,7,0,0,4,6,12,0,11,3,2] [] Required := by
  refine priced 10000 [(441,p 0x1b35491aa40d51caa6414834518828c2),(1030,p 0xa528796294824318818c2),(735,p 0x14a50f2c529018c6),(735,p 0x529434529418c6)] ?_
  decide +kernel

theorem step123125 : Forces 14 118 13 [1,8,0,7,0,0,4,6,0,12,11,3,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a940b49c9a241482c518828c2),(1111,p 0xa94940949c89e314824418820c2),(139,p 0xa92940949c89a294824418820c2)] ?_
  decide +kernel

theorem step75465 : Forces 14 118 12 [1,8,0,7,0,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123121⟩, True.intro⟩, step123122⟩, step123123⟩, True.intro⟩, True.intro⟩, step123124⟩, step123125⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39498 : Forces 14 118 11 [1,8,0,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75460⟩, True.intro⟩, step75461⟩, step75462⟩, True.intro⟩, True.intro⟩, step75463⟩, step75464⟩, step75465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21241 : Forces 14 118 10 [1,8,0,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step39498
  decide +kernel

theorem step11338 : Forces 14 118 9 [1,8,0,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21241
  decide +kernel

theorem step11339 : Forces 14 118 9 [1,0,8,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(485,p 0xdb6d96940a49c9a2394818a3162882),(340,p 0xdb6a94940949c89e314814a3122082),(340,p 0x6db54a4a04a4e44f18a4122082),(243,p 0x6d55494a04a4e44d14a4122082),(97,p 0x36aa64a5034b14a4122082)] ?_
  decide +kernel

theorem step11340 : Forces 14 118 9 [1,0,0,7,8,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11341 : Forces 14 118 9 [1,0,0,7,0,8,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(182,p 0xdb6d9a940b49c524c4c929079a3082),(242,p 0xdb6a94940949c4a4c4472905922082),(970,p 0x6db54a4a04a4e3c62904922082),(121,p 0xd5ac992940529438a1082)] ?_
  decide +kernel

theorem step11342 : Forces 14 118 9 [1,0,0,7,0,0,4,6,8,0,0,3,2] [] Required := by
  refine priced 10004 [(385,p 0xdb66a9235481aa3954c929089a3082),(96,p 0xdb66a9235481aa3954c82906962882),(913,p 0x36a94a48f2c529048e1882),(48,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step11343 : Forces 14 118 9 [1,0,0,7,0,0,4,6,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b2d281493934472906962882),(1,p 0xd9ab51529281293913c62904922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step11344 : Forces 14 118 9 [1,0,0,7,0,0,4,6,0,0,8,3,2] [] Required := by
  refine priced 100 [(3,p 0x6db35281a93934482907962882),(4,p 0x6d525281293913c52905922082),(3,p 0x6d325281293912c529048e1882),(7,p 0x2a992940f2c529048a1082),(8,p 0xa92948f2c529038a1082),(5,p 0x2a4a5234529438a1082)] ?_
  decide +kernel

theorem step4804 : Forces 14 118 8 [1,0,0,7,0,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11338⟩, step11339⟩, True.intro⟩, step11340⟩, step11341⟩, True.intro⟩, True.intro⟩, step11342⟩, step11343⟩, step11344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11345 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75466 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123126 : Forces 14 118 13 [1,8,11,0,7,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step123127 : Forces 14 118 13 [1,8,11,12,7,0,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step123128 : Forces 14 118 13 [1,8,11,0,7,12,4,6,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step155776 : Forces 14 118 14 [1,8,11,0,7,0,4,6,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155777 : Forces 14 118 14 [1,8,11,13,7,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155778 : Forces 14 118 14 [1,8,11,0,7,13,4,6,12,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step155779 : Forces 14 118 14 [1,8,11,0,7,0,4,6,12,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444831458a41842082102)] ?_
  decide +kernel

theorem step155780 : Forces 14 118 14 [1,8,11,0,7,0,4,6,12,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step123129 : Forces 14 118 13 [1,8,11,0,7,0,4,6,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step155776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155777⟩, True.intro⟩, step155778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155779⟩, step155780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123130 : Forces 14 118 13 [1,8,11,0,7,0,4,6,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step155781 : Forces 14 118 14 [1,8,11,0,7,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step155782 : Forces 14 118 14 [1,8,11,13,7,0,4,6,0,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155783 : Forces 14 118 14 [1,8,11,0,7,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155784 : Forces 14 118 14 [1,8,11,0,7,0,4,6,13,0,12,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step155785 : Forces 14 118 14 [1,8,11,0,7,0,4,6,0,13,12,3,2] [] Required := by
  refine priced 6 [(1,p 0x54a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step123131 : Forces 14 118 13 [1,8,11,0,7,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155782⟩, True.intro⟩, step155783⟩, True.intro⟩, True.intro⟩, step155784⟩, step155785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75467 : Forces 14 118 12 [1,8,11,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123127⟩, True.intro⟩, step123128⟩, True.intro⟩, True.intro⟩, step123129⟩, step123130⟩, step123131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123132 : Forces 14 118 13 [1,8,0,11,7,0,4,6,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step123133 : Forces 14 118 13 [1,8,12,11,7,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(952,p 0x6db54a4a0524e4483143188),(477,p 0x36daa5250252722398a),(476,p 0xdaa992940949c398c)] ?_
  decide +kernel

theorem step123134 : Forces 14 118 13 [1,8,0,11,7,12,4,6,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step123135 : Forces 14 118 13 [1,8,0,11,7,0,4,6,12,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step123136 : Forces 14 118 13 [1,8,0,11,7,0,4,6,0,12,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x366ad46cd4a0624e54931441883c518828c2),(790,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155786 : Forces 14 118 14 [1,8,0,11,7,0,4,6,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171332 : Forces 14 118 15 [1,8,13,11,7,0,4,6,0,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step171333 : Forces 14 118 15 [1,8,13,11,7,14,4,6,0,0,12,3,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step171334 : Forces 14 118 15 [1,8,13,11,7,0,4,6,14,0,12,3,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step171335 : Forces 14 118 15 [1,8,13,11,7,0,4,6,0,14,12,3,2] [] Required := by
  refine collision 2 5 9 13 31 ?_
  decide +kernel

theorem step155787 : Forces 14 118 14 [1,8,13,11,7,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step171332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171333⟩, True.intro⟩, True.intro⟩, step171334⟩, step171335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155788 : Forces 14 118 14 [1,8,0,11,7,13,4,6,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step171336 : Forces 14 118 15 [1,8,0,11,7,0,4,6,13,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step171337 : Forces 14 118 15 [1,8,14,11,7,0,4,6,13,0,12,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step171338 : Forces 14 118 15 [1,8,0,11,7,14,4,6,13,0,12,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step171339 : Forces 14 118 15 [1,8,0,11,7,0,4,6,13,14,12,3,2] [] Required := by
  refine priced 10 [(1,p 0x4c831441882c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step155789 : Forces 14 118 14 [1,8,0,11,7,0,4,6,13,0,12,3,2] [] Required := by
  refine splitGap ?_ step171336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171337⟩, True.intro⟩, True.intro⟩, step171338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155790 : Forces 14 118 14 [1,8,0,11,7,0,4,6,0,13,12,3,2] [] Required := by
  refine priced 10001 [(556,p 0x6cb4a0524e4c831441882c518828c2),(555,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step123137 : Forces 14 118 13 [1,8,0,11,7,0,4,6,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155787⟩, True.intro⟩, True.intro⟩, step155788⟩, True.intro⟩, True.intro⟩, step155789⟩, step155790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75468 : Forces 14 118 12 [1,8,0,11,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step123132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123133⟩, True.intro⟩, True.intro⟩, step123134⟩, True.intro⟩, True.intro⟩, step123135⟩, step123136⟩, step123137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75469 : Forces 14 118 12 [1,8,0,0,7,11,4,6,0,0,0,3,2] [] Required := by
  refine priced 9998 [(149,p 0x6db6cd4a06a4e292614929344718838c2),(1045,p 0x1b6d5292812938d24418820c2),(448,p 0x1b555252812938b1c318818c2)] ?_
  decide +kernel

theorem step123138 : Forces 14 118 13 [1,8,0,0,7,0,4,6,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step123139 : Forces 14 118 13 [1,8,12,0,7,0,4,6,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step123140 : Forces 14 118 13 [1,8,0,12,7,0,4,6,11,0,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x36d9aa48b520528e4c931441882c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step123141 : Forces 14 118 13 [1,8,0,0,7,12,4,6,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step123142 : Forces 14 118 13 [1,8,0,0,7,0,4,6,11,12,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step123143 : Forces 14 118 13 [1,8,0,0,7,0,4,6,11,0,12,3,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step75470 : Forces 14 118 12 [1,8,0,0,7,0,4,6,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step123138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123139⟩, step123140⟩, True.intro⟩, step123141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123142⟩, step123143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123144 : Forces 14 118 13 [1,8,0,0,7,0,4,6,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step123145 : Forces 14 118 13 [1,8,12,0,7,0,4,6,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step123146 : Forces 14 118 13 [1,8,0,12,7,0,4,6,0,11,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x366ad46cb4a0524e4c831439882c518828c2),(869,p 0x366ad454a4a0524e44831431882c418820c2)] ?_
  decide +kernel

theorem step123147 : Forces 14 118 13 [1,8,0,0,7,12,4,6,0,11,0,3,2] [] Required := by
  refine priced 9998 [(196,p 0x366ad46cd4a06a4e312614929344718838c2),(131,p 0xd9ab515292814938d24418820c2),(849,p 0xd9ab515292812938d24418820c2),(131,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step123148 : Forces 14 118 13 [1,8,0,0,7,0,4,6,12,11,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step155791 : Forces 14 118 14 [1,8,0,0,7,0,4,6,0,11,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step155792 : Forces 14 118 14 [1,8,13,0,7,0,4,6,0,11,12,3,2] [] Required := by
  refine priced 9999 [(526,p 0x6cb4a0524e4c831478a41852082902),(1053,p 0x1525281293911cc5162106)] ?_
  decide +kernel

theorem step171340 : Forces 14 118 15 [1,8,0,13,7,0,4,6,0,11,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171341 : Forces 14 118 15 [1,8,14,13,7,0,4,6,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 23 ?_
  decide +kernel

theorem step171342 : Forces 14 118 15 [1,8,0,13,7,14,4,6,0,11,12,3,2] [] Required := by
  refine priced 4 [(1,p 0x5494a04a4e24318818c2)] ?_
  decide +kernel

theorem step171343 : Forces 14 118 15 [1,8,0,13,7,0,4,6,14,11,12,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step155793 : Forces 14 118 14 [1,8,0,13,7,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step171340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171341⟩, True.intro⟩, True.intro⟩, step171342⟩, True.intro⟩, True.intro⟩, step171343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155794 : Forces 14 118 14 [1,8,0,0,7,13,4,6,0,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step155795 : Forces 14 118 14 [1,8,0,0,7,0,4,6,13,11,12,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step123149 : Forces 14 118 13 [1,8,0,0,7,0,4,6,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step155791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155792⟩, step155793⟩, True.intro⟩, step155794⟩, True.intro⟩, True.intro⟩, step155795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75471 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step123144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123145⟩, step123146⟩, True.intro⟩, step123147⟩, True.intro⟩, True.intro⟩, step123148⟩, True.intro⟩, step123149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123150 : Forces 14 118 13 [1,8,0,0,7,0,4,6,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step155796 : Forces 14 118 14 [1,8,12,0,7,0,4,6,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step155797 : Forces 14 118 14 [1,8,12,13,7,0,4,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step155798 : Forces 14 118 14 [1,8,12,0,7,13,4,6,0,0,11,3,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step155799 : Forces 14 118 14 [1,8,12,0,7,0,4,6,13,0,11,3,2] [] Required := by
  refine priced 10000 [(1111,p 0xd94a4911cc5162106),(2222,p 0x14a5073182908),(2223,p 0xa5282108)] ?_
  decide +kernel

theorem step155800 : Forces 14 118 14 [1,8,12,0,7,0,4,6,0,13,11,3,2] [] Required := by
  refine priced 10008 [(313,p 0x6cd4a0624e4c931488c41852082902),(1250,p 0x1525281293911cc5162106),(2500,p 0x2108)] ?_
  decide +kernel

theorem step123151 : Forces 14 118 13 [1,8,12,0,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step155796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155797⟩, True.intro⟩, step155798⟩, True.intro⟩, True.intro⟩, step155799⟩, step155800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155801 : Forces 14 118 14 [1,8,0,12,7,0,4,6,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179597 : Forces 14 118 16 [1,8,13,12,7,0,4,6,0,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x36d96940a49c99062873103186),(2,p 0x1b54a4a04a4e4473143188),(2,p 0x55325281e318a)] ?_
  decide +kernel

theorem step179598 : Forces 14 118 16 [1,8,13,12,7,15,4,6,0,0,11,3,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step179599 : Forces 14 118 16 [1,8,13,12,7,0,4,6,15,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179600 : Forces 14 118 16 [1,8,13,12,7,0,4,6,0,15,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a50252722398a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step171344 : Forces 14 118 15 [1,8,13,12,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step179597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179598⟩, True.intro⟩, True.intro⟩, step179599⟩, step179600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155802 : Forces 14 118 14 [1,8,13,12,7,0,4,6,0,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171344
  decide +kernel

theorem step155803 : Forces 14 118 14 [1,8,0,12,7,13,4,6,0,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step155804 : Forces 14 118 14 [1,8,0,12,7,0,4,6,13,0,11,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179601 : Forces 14 118 16 [1,8,0,12,7,0,4,6,0,13,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179602 : Forces 14 118 16 [1,8,15,12,7,0,4,6,0,13,11,3,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step179603 : Forces 14 118 16 [1,8,0,12,7,15,4,6,0,13,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step179604 : Forces 14 118 16 [1,8,0,12,7,0,4,6,15,13,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step171345 : Forces 14 118 15 [1,8,0,12,7,0,4,6,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step179601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179602⟩, True.intro⟩, True.intro⟩, step179603⟩, True.intro⟩, True.intro⟩, step179604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155805 : Forces 14 118 14 [1,8,0,12,7,0,4,6,0,13,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171345
  decide +kernel

theorem step123152 : Forces 14 118 13 [1,8,0,12,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step155801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155802⟩, True.intro⟩, True.intro⟩, step155803⟩, True.intro⟩, True.intro⟩, step155804⟩, step155805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123153 : Forces 14 118 13 [1,8,0,0,7,12,4,6,0,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step123154 : Forces 14 118 13 [1,8,0,0,7,0,4,6,12,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step123155 : Forces 14 118 13 [1,8,0,0,7,0,4,6,0,12,11,3,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a940d49ca9262913c518828c2),(1177,p 0xa92940949c88e628b24318818c2),(2058,p 0x1218c6)] ?_
  decide +kernel

theorem step75472 : Forces 14 118 12 [1,8,0,0,7,0,4,6,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step123150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123151⟩, step123152⟩, True.intro⟩, step123153⟩, True.intro⟩, True.intro⟩, step123154⟩, step123155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39499 : Forces 14 118 11 [1,8,0,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75467⟩, step75468⟩, True.intro⟩, step75469⟩, True.intro⟩, True.intro⟩, step75470⟩, step75471⟩, step75472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21242 : Forces 14 118 10 [1,8,0,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step39499
  decide +kernel

theorem step11346 : Forces 14 118 9 [1,8,0,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21242
  decide +kernel

theorem step11347 : Forces 14 118 9 [1,0,8,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0xdb6d9a940d49ca94629320831e3882),(52,p 0xdb6d9a940d49ca9262911c83162882),(70,p 0xdb6d96940a49c990628f1883162882),(997,p 0xdb6a94940a49c890628b1483122082),(135,p 0xdb6a92940949c890628b1483122082),(531,p 0xdaa992940949c78c628b10830e1882)] ?_
  decide +kernel

theorem step11348 : Forces 14 118 9 [1,0,0,8,7,0,4,6,0,0,0,3,2] [] Required := by
  refine priced 100 [(4,p 0xdb6d96940a49c99062883106962882),(4,p 0xdb6d96940a49c99062873106962882),(2,p 0xdb6a94940949c89062873105962882),(2,p 0x1ab5894a438a1082),(1,p 0x316b0a1082),(7,p 0xa1082)] ?_
  decide +kernel

theorem step11349 : Forces 14 118 9 [1,0,0,0,7,8,4,6,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e25261e5962882),(357,p 0x36caa4a502527164922082),(358,p 0x36caa4a5025271648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11350 : Forces 14 118 9 [1,0,0,0,7,0,4,6,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11351 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11352 : Forces 14 118 9 [1,0,0,0,7,0,4,6,0,0,8,3,2] [] Required := by
  refine priced 10000 [(188,p 0x6db352818939324c5226962882),(672,p 0x6d5252812939120c51a58e1882),(242,p 0x6d525281293911cc51658e1882),(215,p 0x6d5252812938f1cc51658e1882),(242,p 0x6d5252812938f1cc51648e1882),(323,p 0x1525291638a1082),(1183,p 0x25291238a1082)] ?_
  decide +kernel

theorem step4805 : Forces 14 118 8 [1,0,0,0,7,0,4,6,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11346⟩, step11347⟩, step11348⟩, True.intro⟩, step11349⟩, True.intro⟩, True.intro⟩, step11350⟩, step11351⟩, step11352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4806 : Forces 14 118 8 [1,0,0,0,0,7,4,6,0,0,0,3,2] [] Required := by
  refine priced 10000 [(230,p 0x1b6db35281a938d498aa68a24082),(804,p 0xdb6a94940949c79a4922082),(345,p 0x6d54c94a069238e1882)] ?_
  decide +kernel

theorem step4807 : Forces 14 118 8 [1,0,0,0,0,0,4,6,7,0,0,3,2] [] Required := by
  refine priced 10001 [(41,p 0x1b6cd5246a90354736baa9a64882),(163,p 0x1b6cd5246a9035472a9a26962882),(245,p 0x1b6cd5245a9029472689e6962882),(163,p 0x1b6cd5245a9029472689e5962882),(898,p 0x6d529492259648e1882)] ?_
  decide +kernel

theorem step4808 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1b356a2e525029272289a5922082)] ?_
  decide +kernel

theorem step4809 : Forces 14 118 8 [1,0,0,0,0,0,4,6,0,0,7,3,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step4810 : Forces 14 118 8 [1,0,0,0,0,0,4,0,6,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49729072689e6962882),(2,p 0x36d94a49525072279a4922082),(2,p 0xd94a51321071e69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21243 : Forces 14 118 10 [1,7,0,0,0,0,4,0,6,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118

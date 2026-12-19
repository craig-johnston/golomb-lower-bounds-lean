import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7299 : Forces 14 118 9 [1,3,0,0,7,0,5,6,0,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db6d96940a49c990628f34518828c2),(2,p 0x36db6a94940949c88e628d24418820c2),(2,p 0x1b6d54c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7300 : Forces 14 118 9 [1,3,8,0,7,0,5,6,0,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step7301 : Forces 14 118 9 [1,3,0,8,7,0,5,6,0,0,0,0,2] [] Required := by
  refine priced 10002 [(170,p 0x1b6db6cb4a0524e4c8314418834518828c2),(625,p 0x1b6db6cb4a0524e4c8314398834518828c2),(171,p 0x1b6db54a4a04a4e4c831439882c518828c2),(57,p 0x1b6d95494a04a4e44731431882c518828c2)] ?_
  decide +kernel

theorem step7302 : Forces 14 118 9 [1,3,0,0,7,8,5,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1b6db6cd4a06a4e2d2616929544818840c2),(714,p 0x6db6d5292812938d24418820c2),(477,p 0x36daa99294091c318818c2)] ?_
  decide +kernel

theorem step7303 : Forces 14 118 9 [1,3,0,0,7,0,5,6,8,0,0,0,2] [] Required := by
  refine priced 10003 [(247,p 0x1b6db354916a40b51c99262912c518828c2),(741,p 0x1b6db2d4916a40a51c990628d2c518828c2),(247,p 0x1b6ca52878e628b1c318818c2),(123,p 0x1b6ca52878c62891c318818c2),(247,p 0x325ad6)] ?_
  decide +kernel

theorem step7304 : Forces 14 118 9 [1,3,0,0,7,0,5,6,0,8,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x1b6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step15117 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15118 : Forces 14 118 10 [1,3,9,0,7,0,5,6,0,0,8,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step15119 : Forces 14 118 10 [1,3,0,9,7,0,5,6,0,0,8,0,2] [] Required := by
  refine priced 10001 [(112,p 0xd9ac59b6cb4a0524e4c9314418834518828c2),(675,p 0xd9ac59b6cb4a0524e4c8314398834518828c2),(112,p 0xd9ac59b5ca4a04a4e4c8314398834518828c2),(112,p 0xd9ac59b5494a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step15120 : Forces 14 118 10 [1,3,0,0,7,9,5,6,0,0,8,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15121 : Forces 14 118 10 [1,3,0,0,7,0,5,6,9,0,8,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15122 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,9,8,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15123 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,0,8,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7305 : Forces 14 118 9 [1,3,0,0,7,0,5,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step15117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15118⟩, step15119⟩, True.intro⟩, step15120⟩, True.intro⟩, True.intro⟩, step15121⟩, step15122⟩, True.intro⟩, step15123⟩, True.intro⟩
  decide +kernel

theorem step15124 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step15125 : Forces 14 118 10 [1,3,9,0,7,0,5,6,0,0,0,8,2] [] Required := by
  refine priced 10001 [(741,p 0x6db5ca4a0524e44831458a41852082902),(740,p 0x6d754a4a04a4e44831458841842082102),(371,p 0x36aa64a503c63142108),(741,p 0x2e5294)] ?_
  decide +kernel

theorem step15126 : Forces 14 118 10 [1,3,0,9,7,0,5,6,0,0,0,8,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(371,p 0x6db6ca4a04a4e4c831439882c518828c2),(370,p 0x6db5ca4a04a4e44831439882c518828c2),(370,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step15127 : Forces 14 118 10 [1,3,0,0,7,9,5,6,0,0,0,8,2] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f2c518828c2),(377,p 0x36db25250292712930f2c518828c2),(189,p 0x36db25250292712930f2c418820c2),(94,p 0x1b6d5252812938b24418820c2),(189,p 0x1b655252812938b24418820c2),(377,p 0x1b655252812938b24318818c2),(94,p 0x1b5d5252812938b24318818c2)] ?_
  decide +kernel

theorem step15128 : Forces 14 118 10 [1,3,0,0,7,0,5,6,9,0,0,8,2] [] Required := by
  refine priced 10000 [(317,p 0x6db354916a40a51c992628f2c518828c2),(159,p 0x6db314916a40a51c992628f2c518828c2),(318,p 0x6db314916a40a51c992628d2c518828c2),(158,p 0x6db2d4914a40a51c990628d2c518828c2),(318,p 0x6ca52878c628b1c318818c2),(159,p 0x1b294a0c630b1c318818c2)] ?_
  decide +kernel

theorem step15129 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,9,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8b94940a49c890628d2c418820c2)] ?_
  decide +kernel

theorem step91921 : Forces 14 118 13 [1,3,0,0,7,0,5,6,0,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91922 : Forces 14 118 13 [1,3,12,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step91923 : Forces 14 118 13 [1,3,0,12,7,0,5,6,0,0,9,8,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step91924 : Forces 14 118 13 [1,3,0,0,7,12,5,6,0,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step135482 : Forces 14 118 14 [1,3,0,0,7,0,5,6,12,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step135483 : Forces 14 118 14 [1,3,13,0,7,0,5,6,12,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135484 : Forces 14 118 14 [1,3,0,13,7,0,5,6,12,0,9,8,2] [] Required := by
  refine priced 9 [(1,p 0xd96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step135485 : Forces 14 118 14 [1,3,0,0,7,13,5,6,12,0,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135486 : Forces 14 118 14 [1,3,0,0,7,0,5,6,12,13,9,8,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step91925 : Forces 14 118 13 [1,3,0,0,7,0,5,6,12,0,9,8,2] [] Required := by
  refine splitGap ?_ step135482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135483⟩, step135484⟩, True.intro⟩, step135485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135487 : Forces 14 118 14 [1,3,0,0,7,0,5,6,0,12,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135488 : Forces 14 118 14 [1,3,13,0,7,0,5,6,0,12,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135489 : Forces 14 118 14 [1,3,0,13,7,0,5,6,0,12,9,8,2] [] Required := by
  refine priced 10000 [(370,p 0x64b4a0524e4c831441882c518828c2),(371,p 0x64b4a0524e4c831439882c518828c2),(370,p 0x5ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step135490 : Forces 14 118 14 [1,3,0,0,7,13,5,6,0,12,9,8,2] [] Required := by
  refine collision 4 8 9 13 31 ?_
  decide +kernel

theorem step135491 : Forces 14 118 14 [1,3,0,0,7,0,5,6,13,12,9,8,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91926 : Forces 14 118 13 [1,3,0,0,7,0,5,6,0,12,9,8,2] [] Required := by
  refine splitGap ?_ step135487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135488⟩, step135489⟩, True.intro⟩, step135490⟩, True.intro⟩, True.intro⟩, step135491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52670 : Forces 14 118 12 [1,3,0,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step91921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91922⟩, step91923⟩, True.intro⟩, step91924⟩, True.intro⟩, True.intro⟩, step91925⟩, step91926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28520 : Forces 14 118 11 [1,3,0,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step52670
  decide +kernel

theorem step15130 : Forces 14 118 10 [1,3,0,0,7,0,5,6,0,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step28520
  decide +kernel

theorem step7306 : Forces 14 118 9 [1,3,0,0,7,0,5,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step15124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15125⟩, step15126⟩, True.intro⟩, step15127⟩, True.intro⟩, True.intro⟩, step15128⟩, step15129⟩, step15130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3177 : Forces 14 118 8 [1,3,0,0,7,0,5,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7300⟩, step7301⟩, True.intro⟩, step7302⟩, True.intro⟩, True.intro⟩, step7303⟩, step7304⟩, step7305⟩, step7306⟩, True.intro⟩
  decide +kernel

theorem step3178 : Forces 14 118 8 [1,3,0,0,0,7,5,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(195,p 0x36db6d9a940d49c5a4c55344818840c2),(33,p 0x36db6d96940a49c524c45124418820c2),(65,p 0x36db6d96940a49c524c44f24418820c2),(32,p 0x36db6a94940949c4a4c44f24418820c2),(732,p 0x1b6db54a4a04a4e3cd24418820c2),(32,p 0x1b6db5494a04a4e3cd24418820c2),(374,p 0xdb6aa64a503491c318818c2)] ?_
  decide +kernel

theorem step3179 : Forces 14 118 8 [1,3,0,0,0,0,5,6,7,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0x36db66a9235481aa3954d33c618830c2),(52,p 0x36db66a922d4816a3934d12c518828c2),(261,p 0x36db66a922d4816a3934cf2c518828c2),(52,p 0x36db65a922d4814a3934cf2c518828c2),(521,p 0x1b6d7294914a4113cb24418820c2),(520,p 0xdb6a94a48f2cb1c318818c2),(157,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step3180 : Forces 14 118 8 [1,3,0,0,0,0,5,6,0,7,0,0,2] [] Required := by
  refine priced 10003 [(714,p 0x36d9ab517292814939144f2c418820c2),(715,p 0x36d9ab517292814939144b2c418820c2)] ?_
  decide +kernel

theorem step7307 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7308 : Forces 14 118 9 [1,3,8,0,0,0,5,6,0,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step15131 : Forces 14 118 10 [1,3,0,8,0,0,5,6,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15132 : Forces 14 118 10 [1,3,9,8,0,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 10001 [(376,p 0xd9ac59b6cb4a0524e4d11ca40a51852882942),(422,p 0xd9ac59b64a4a0524e4d11ca40a51852882942),(94,p 0x1b358b36b92940949c89e3148),(235,p 0x1b358b32a92940949c89e2948),(141,p 0x366b165d5252822394a),(47,p 0x366b1655325281e314a),(93,p 0xd9ac59525291e294a),(47,p 0x18c6094a4318c),(1127,p 0x6318)] ?_
  decide +kernel

theorem step15133 : Forces 14 118 10 [1,3,0,8,9,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15134 : Forces 14 118 10 [1,3,0,8,0,9,5,6,0,0,7,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(769,p 0x6cd62cdaa525025271e314824418820c2),(770,p 0xc6304a52)] ?_
  decide +kernel

theorem step15135 : Forces 14 118 10 [1,3,0,8,0,0,5,6,9,0,7,0,2] [] Required := by
  refine priced 9999 [(769,p 0xd9ac59b354916a40a51c9a241482c518828c2),(513,p 0x366b165ca52489a294824418820c2),(256,p 0xc630318c)] ?_
  decide +kernel

theorem step15136 : Forces 14 118 10 [1,3,0,8,0,0,5,6,0,9,7,0,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ac58d628d9a940c49caa241482c518828c2),(351,p 0xd9ac58d628b96940a49c8a239482c518828c2),(878,p 0xd9ac58d628a94940949c89e314824418820c2),(175,p 0xd630294a)] ?_
  decide +kernel

theorem step15137 : Forces 14 118 10 [1,3,0,8,0,0,5,6,0,0,7,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7309 : Forces 14 118 9 [1,3,0,8,0,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15132⟩, True.intro⟩, step15133⟩, step15134⟩, True.intro⟩, True.intro⟩, step15135⟩, step15136⟩, True.intro⟩, step15137⟩, True.intro⟩
  decide +kernel

theorem step15138 : Forces 14 118 10 [1,3,0,0,8,0,5,6,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15139 : Forces 14 118 10 [1,3,9,0,8,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step15140 : Forces 14 118 10 [1,3,0,9,8,0,5,6,0,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15141 : Forces 14 118 10 [1,3,0,0,8,9,5,6,0,0,7,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15142 : Forces 14 118 10 [1,3,0,0,8,0,5,6,9,0,7,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15143 : Forces 14 118 10 [1,3,0,0,8,0,5,6,0,9,7,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15144 : Forces 14 118 10 [1,3,0,0,8,0,5,6,0,0,7,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7310 : Forces 14 118 9 [1,3,0,0,8,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15139⟩, step15140⟩, True.intro⟩, step15141⟩, True.intro⟩, True.intro⟩, step15142⟩, step15143⟩, True.intro⟩, step15144⟩, True.intro⟩
  decide +kernel

theorem step7311 : Forces 14 118 9 [1,3,0,0,0,8,5,6,0,0,7,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step7312 : Forces 14 118 9 [1,3,0,0,0,0,5,6,8,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7313 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,8,7,0,2] [] Required := by
  refine priced 10000 [(324,p 0x1b358b1ac5172d2814939144f2c518828c2),(96,p 0x1b358b1ac5172d2814939144d2c418820c2),(420,p 0x1b358b1ac5172d2814939144d24418820c2),(95,p 0x1b358b1ac51729281293913cd24418820c2),(401,p 0x1b358b1ac51529281293913cd24418820c2),(95,p 0x1b358b1ac51529281293913cb24418820c2),(115,p 0x6cd62c992940f3491c318818c2),(477,p 0xd630294a)] ?_
  decide +kernel

theorem step15145 : Forces 14 118 10 [1,3,0,0,0,0,5,6,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step15146 : Forces 14 118 10 [1,3,9,0,0,0,5,6,0,0,7,8,2] [] Required := by
  refine priced 11 [(1,p 0x36a94940949c89e68841842082102),(1,p 0x174c94a079a2108),(1,p 0x174c94a06962108),(1,p 0x154c94a06962108)] ?_
  decide +kernel

theorem step91927 : Forces 14 118 13 [1,3,0,9,0,0,5,6,0,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91928 : Forces 14 118 13 [1,3,12,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135492 : Forces 14 118 14 [1,3,0,9,12,0,5,6,0,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135493 : Forces 14 118 14 [1,3,13,9,12,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162098 : Forces 14 118 15 [1,3,0,9,12,13,5,6,0,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162099 : Forces 14 118 15 [1,3,14,9,12,13,5,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162100 : Forces 14 118 15 [1,3,0,9,12,13,5,6,14,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162101 : Forces 14 118 15 [1,3,0,9,12,13,5,6,0,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135494 : Forces 14 118 14 [1,3,0,9,12,13,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step162098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162100⟩, step162101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162102 : Forces 14 118 15 [1,3,0,9,12,0,5,6,13,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162103 : Forces 14 118 15 [1,3,14,9,12,0,5,6,13,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162104 : Forces 14 118 15 [1,3,0,9,12,14,5,6,13,0,7,8,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162105 : Forces 14 118 15 [1,3,0,9,12,0,5,6,13,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135495 : Forces 14 118 14 [1,3,0,9,12,0,5,6,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step162102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162103⟩, True.intro⟩, True.intro⟩, step162104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135496 : Forces 14 118 14 [1,3,0,9,12,0,5,6,0,13,7,8,2] [] Required := by
  refine priced 10004 [(556,p 0x6cb4a05a4e4c831441882c518828c2),(833,p 0x2a4a50252722398a24418820c2)] ?_
  decide +kernel

theorem step91929 : Forces 14 118 13 [1,3,0,9,12,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step135492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135493⟩, True.intro⟩, True.intro⟩, step135494⟩, True.intro⟩, True.intro⟩, step135495⟩, step135496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91930 : Forces 14 118 13 [1,3,0,9,0,12,5,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step135497 : Forces 14 118 14 [1,3,0,9,0,0,5,6,12,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135498 : Forces 14 118 14 [1,3,13,9,0,0,5,6,12,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162106 : Forces 14 118 15 [1,3,0,9,13,0,5,6,12,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162107 : Forces 14 118 15 [1,3,14,9,13,0,5,6,12,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181116 : Forces 14 118 17 [1,3,0,9,13,14,5,6,12,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181117 : Forces 14 118 17 [1,3,16,9,13,14,5,6,12,0,7,8,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step181118 : Forces 14 118 17 [1,3,0,9,13,14,5,6,12,16,7,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step174289 : Forces 14 118 16 [1,3,0,9,13,14,5,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step181116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162108 : Forces 14 118 15 [1,3,0,9,13,14,5,6,12,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174289
  decide +kernel

theorem step162109 : Forces 14 118 15 [1,3,0,9,13,0,5,6,12,14,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step135499 : Forces 14 118 14 [1,3,0,9,13,0,5,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step162106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162107⟩, True.intro⟩, True.intro⟩, step162108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135500 : Forces 14 118 14 [1,3,0,9,0,13,5,6,12,0,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135501 : Forces 14 118 14 [1,3,0,9,0,0,5,6,12,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step91931 : Forces 14 118 13 [1,3,0,9,0,0,5,6,12,0,7,8,2] [] Required := by
  refine splitGap ?_ step135497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135498⟩, True.intro⟩, step135499⟩, step135500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91932 : Forces 14 118 13 [1,3,0,9,0,0,5,6,0,12,7,8,2] [] Required := by
  refine priced 10002 [(222,p 0xd9a940b49c9a241482c518828c2),(222,p 0xb94940949c89e314824418820c2),(889,p 0xa94940949c89e314824418820c2),(223,p 0xa94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step52671 : Forces 14 118 12 [1,3,0,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step91927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91928⟩, True.intro⟩, step91929⟩, step91930⟩, True.intro⟩, True.intro⟩, step91931⟩, step91932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28521 : Forces 14 118 11 [1,3,0,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step52671
  decide +kernel

theorem step15147 : Forces 14 118 10 [1,3,0,9,0,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step28521
  decide +kernel

theorem step91933 : Forces 14 118 13 [1,3,0,0,9,0,5,6,0,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91934 : Forces 14 118 13 [1,3,12,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135502 : Forces 14 118 14 [1,3,0,12,9,0,5,6,0,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135503 : Forces 14 118 14 [1,3,13,12,9,0,5,6,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135504 : Forces 14 118 14 [1,3,0,12,9,13,5,6,0,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x174c94a04a4e1c318818c2)] ?_
  decide +kernel

theorem step162110 : Forces 14 118 15 [1,3,0,12,9,0,5,6,13,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162111 : Forces 14 118 15 [1,3,14,12,9,0,5,6,13,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162112 : Forces 14 118 15 [1,3,0,12,9,14,5,6,13,0,7,8,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162113 : Forces 14 118 15 [1,3,0,12,9,0,5,6,13,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step135505 : Forces 14 118 14 [1,3,0,12,9,0,5,6,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step162110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162111⟩, True.intro⟩, True.intro⟩, step162112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162114 : Forces 14 118 15 [1,3,0,12,9,0,5,6,0,13,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162115 : Forces 14 118 15 [1,3,14,12,9,0,5,6,0,13,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162116 : Forces 14 118 15 [1,3,0,12,9,14,5,6,0,13,7,8,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step162117 : Forces 14 118 15 [1,3,0,12,9,0,5,6,14,13,7,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step135506 : Forces 14 118 14 [1,3,0,12,9,0,5,6,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step162114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162115⟩, True.intro⟩, True.intro⟩, step162116⟩, True.intro⟩, True.intro⟩, step162117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91935 : Forces 14 118 13 [1,3,0,12,9,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step135502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135503⟩, True.intro⟩, True.intro⟩, step135504⟩, True.intro⟩, True.intro⟩, step135505⟩, step135506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91936 : Forces 14 118 13 [1,3,0,0,9,12,5,6,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91937 : Forces 14 118 13 [1,3,0,0,9,0,5,6,12,0,7,8,2] [] Required := by
  refine priced 9999 [(476,p 0x1b354918a40b51c99262912c518828c2),(476,p 0xb52888c628b1c318818c2),(1429,p 0x2d4a0e630b1c318818c2)] ?_
  decide +kernel

theorem step135507 : Forces 14 118 14 [1,3,0,0,9,0,5,6,0,12,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135508 : Forces 14 118 14 [1,3,13,0,9,0,5,6,0,12,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162118 : Forces 14 118 15 [1,3,0,13,9,0,5,6,0,12,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162119 : Forces 14 118 15 [1,3,14,13,9,0,5,6,0,12,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162120 : Forces 14 118 15 [1,3,0,13,9,14,5,6,0,12,7,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step162121 : Forces 14 118 15 [1,3,0,13,9,0,5,6,14,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step135509 : Forces 14 118 14 [1,3,0,13,9,0,5,6,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step162118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162119⟩, True.intro⟩, True.intro⟩, step162120⟩, True.intro⟩, True.intro⟩, step162121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135510 : Forces 14 118 14 [1,3,0,0,9,13,5,6,0,12,7,8,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step135511 : Forces 14 118 14 [1,3,0,0,9,0,5,6,13,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step91938 : Forces 14 118 13 [1,3,0,0,9,0,5,6,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step135507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135508⟩, step135509⟩, True.intro⟩, step135510⟩, True.intro⟩, True.intro⟩, step135511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52672 : Forces 14 118 12 [1,3,0,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step91933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91934⟩, step91935⟩, True.intro⟩, step91936⟩, True.intro⟩, True.intro⟩, step91937⟩, step91938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28522 : Forces 14 118 11 [1,3,0,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step52672
  decide +kernel

theorem step15148 : Forces 14 118 10 [1,3,0,0,9,0,5,6,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step28522
  decide +kernel

theorem step15149 : Forces 14 118 10 [1,3,0,0,0,9,5,6,0,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xaa64a503491c318818c2),(2,p 0x152529162108)] ?_
  decide +kernel

theorem step15150 : Forces 14 118 10 [1,3,0,0,0,0,5,6,9,0,7,8,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step15151 : Forces 14 118 10 [1,3,0,0,0,0,5,6,0,9,7,8,2] [] Required := by
  refine priced 10002 [(556,p 0x1729281293913cd24418820c2),(555,p 0x1729281293913cb24418820c2),(556,p 0x1529281293913cb24418820c2),(555,p 0x94a47962108),(2222,p 0x294a)] ?_
  decide +kernel

theorem step7314 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step15145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15146⟩, step15147⟩, step15148⟩, step15149⟩, True.intro⟩, True.intro⟩, step15150⟩, step15151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3181 : Forces 14 118 8 [1,3,0,0,0,0,5,6,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step7307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7308⟩, step7309⟩, step7310⟩, step7311⟩, True.intro⟩, True.intro⟩, step7312⟩, step7313⟩, True.intro⟩, step7314⟩, True.intro⟩
  decide +kernel

end Pure14L118

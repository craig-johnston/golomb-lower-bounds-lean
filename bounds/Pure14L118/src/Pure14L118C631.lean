import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step18606 : Forces 14 118 10 [1,4,0,0,0,0,3,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step18607 : Forces 14 118 10 [1,4,9,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(645,p 0xdb6b94940a49c9a258a41852082902),(968,p 0xdb2a92940949c89e58841842082102),(322,p 0x5d525291e294a),(323,p 0x175494a4294a),(323,p 0x5494a4294a)] ?_
  decide +kernel

theorem step66745 : Forces 14 118 12 [1,4,0,9,0,0,3,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step66746 : Forces 14 118 12 [1,4,11,9,0,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4d11ca40a51852882942),(715,p 0xdb2a92940949c89e2948)] ?_
  decide +kernel

theorem step66747 : Forces 14 118 12 [1,4,0,9,11,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step66748 : Forces 14 118 12 [1,4,0,9,0,11,3,7,0,0,0,6,2] [] Required := by
  refine priced 9998 [(217,p 0x6db5ca4a0524e25262239482c418820c2),(544,p 0x6db5ca4a0524e252622394824418820c2),(217,p 0x6db54a4a04a4e252622394824418820c2),(326,p 0x36daa525025271e314824418820c2),(326,p 0x36ba64a5025271e294824418820c2)] ?_
  decide +kernel

theorem step113351 : Forces 14 118 13 [1,4,0,9,0,0,3,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step113352 : Forces 14 118 13 [1,4,12,9,0,0,3,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step113353 : Forces 14 118 13 [1,4,0,9,12,0,3,7,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step113354 : Forces 14 118 13 [1,4,0,9,0,12,3,7,11,0,0,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b6cb524529029472239482c418820c2),(1,p 0xdb6529229481e314824418820c2),(1,p 0x6d729491e294824418820c2)] ?_
  decide +kernel

theorem step113355 : Forces 14 118 13 [1,4,0,9,0,0,3,7,11,12,0,6,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad4356916b40b59caa241482c518828c2),(257,p 0x366ad4356916b40b59c9a239482c518828c2),(256,p 0xd9ab50b5a49a239482c518828c2),(513,p 0x6cc5a889e294824418820c2)] ?_
  decide +kernel

theorem step113356 : Forces 14 118 13 [1,4,0,9,0,0,3,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step66749 : Forces 14 118 12 [1,4,0,9,0,0,3,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step113351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113352⟩, True.intro⟩, step113353⟩, step113354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113355⟩, step113356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113357 : Forces 14 118 13 [1,4,0,9,0,0,3,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step113358 : Forces 14 118 13 [1,4,12,9,0,0,3,7,0,11,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x366ad454a4a0524e4d11ca40a51852882942),(476,p 0xd9ab51529281493913c62902946),(238,p 0xd9ab51529281493913452902946),(477,p 0x6cd5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step113359 : Forces 14 118 13 [1,4,0,9,12,0,3,7,0,11,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cb4a0524e4c831439882c518828c2),(741,p 0x366ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step113360 : Forces 14 118 13 [1,4,0,9,0,12,3,7,0,11,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad45ca4a0524e25262239482c518828c2),(392,p 0x366ad45ca4a0524e252622394824418820c2),(196,p 0x366ad454a4a0524e252622394824418820c2),(785,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step113361 : Forces 14 118 13 [1,4,0,9,0,0,3,7,12,11,0,6,2] [] Required := by
  refine priced 10000 [(256,p 0x366ad4356916b40b59caa241482c518828c2),(257,p 0x366ad4356916b40b59c9a239482c518828c2),(256,p 0xd9ab50b5a49a239482c518828c2),(513,p 0x6cc5a889e294824418820c2)] ?_
  decide +kernel

theorem step113362 : Forces 14 118 13 [1,4,0,9,0,0,3,7,0,11,12,6,2] [] Required := by
  refine priced 9999 [(189,p 0xd96940b49c9a241482c518828c2),(377,p 0xb94940a49c9a239482c418820c2),(943,p 0xa94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step66750 : Forces 14 118 12 [1,4,0,9,0,0,3,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step113357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113358⟩, True.intro⟩, step113359⟩, step113360⟩, True.intro⟩, True.intro⟩, step113361⟩, True.intro⟩, step113362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113363 : Forces 14 118 13 [1,4,0,9,0,0,3,7,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step113364 : Forces 14 118 13 [1,4,12,9,0,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step150555 : Forces 14 118 14 [1,4,0,9,12,0,3,7,0,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150556 : Forces 14 118 14 [1,4,13,9,12,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150557 : Forces 14 118 14 [1,4,0,9,12,13,3,7,0,0,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x36b94940a49c4a4c2c518828c2),(1,p 0x36b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step168262 : Forces 14 118 15 [1,4,0,9,12,0,3,7,13,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168263 : Forces 14 118 15 [1,4,14,9,12,0,3,7,13,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168264 : Forces 14 118 15 [1,4,0,9,12,14,3,7,13,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168265 : Forces 14 118 15 [1,4,0,9,12,0,3,7,13,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150558 : Forces 14 118 14 [1,4,0,9,12,0,3,7,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step168262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168263⟩, True.intro⟩, True.intro⟩, step168264⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168266 : Forces 14 118 15 [1,4,0,9,12,0,3,7,0,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168267 : Forces 14 118 15 [1,4,14,9,12,0,3,7,0,13,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168268 : Forces 14 118 15 [1,4,0,9,12,14,3,7,0,13,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168269 : Forces 14 118 15 [1,4,0,9,12,0,3,7,14,13,11,6,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step150559 : Forces 14 118 14 [1,4,0,9,12,0,3,7,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step168266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168267⟩, True.intro⟩, True.intro⟩, step168268⟩, True.intro⟩, True.intro⟩, step168269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113365 : Forces 14 118 13 [1,4,0,9,12,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step150555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150556⟩, True.intro⟩, True.intro⟩, step150557⟩, True.intro⟩, True.intro⟩, step150558⟩, step150559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113366 : Forces 14 118 13 [1,4,0,9,0,12,3,7,0,0,11,6,2] [] Required := by
  refine priced 33 [(3,p 0x1b5ca4a0524e25262239482c418820c2),(1,p 0xdaa525025271e314824418820c2),(1,p 0xbaa4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step113367 : Forces 14 118 13 [1,4,0,9,0,0,3,7,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step150560 : Forces 14 118 14 [1,4,0,9,0,0,3,7,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step150561 : Forces 14 118 14 [1,4,13,9,0,0,3,7,0,12,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168270 : Forces 14 118 15 [1,4,0,9,13,0,3,7,0,12,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168271 : Forces 14 118 15 [1,4,14,9,13,0,3,7,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168272 : Forces 14 118 15 [1,4,0,9,13,14,3,7,0,12,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168273 : Forces 14 118 15 [1,4,0,9,13,0,3,7,14,12,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150562 : Forces 14 118 14 [1,4,0,9,13,0,3,7,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step168270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168271⟩, True.intro⟩, True.intro⟩, step168272⟩, True.intro⟩, True.intro⟩, step168273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150563 : Forces 14 118 14 [1,4,0,9,0,13,3,7,0,12,11,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step150564 : Forces 14 118 14 [1,4,0,9,0,0,3,7,13,12,11,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113368 : Forces 14 118 13 [1,4,0,9,0,0,3,7,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step150560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150561⟩, True.intro⟩, step150562⟩, step150563⟩, True.intro⟩, True.intro⟩, step150564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66751 : Forces 14 118 12 [1,4,0,9,0,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step113363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113364⟩, True.intro⟩, step113365⟩, step113366⟩, True.intro⟩, True.intro⟩, step113367⟩, step113368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35053 : Forces 14 118 11 [1,4,0,9,0,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step66745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66746⟩, True.intro⟩, step66747⟩, step66748⟩, True.intro⟩, True.intro⟩, step66749⟩, step66750⟩, step66751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18608 : Forces 14 118 10 [1,4,0,9,0,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step35053
  decide +kernel

theorem step66752 : Forces 14 118 12 [1,4,0,0,9,0,3,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step66753 : Forces 14 118 12 [1,4,11,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6db5ca4a0524e4c831468a41852082902),(1,p 0x6db54a4a0524e44831458a41842082102),(1,p 0xdaa99294073182108)] ?_
  decide +kernel

theorem step66754 : Forces 14 118 12 [1,4,0,11,9,0,3,7,0,0,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6db5ca4a0524e4c831439882c518828c2),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step66755 : Forces 14 118 12 [1,4,0,0,9,11,3,7,0,0,0,6,2] [] Required := by
  refine priced 10000 [(189,p 0x36db65250292712930f2c518828c2),(377,p 0x36db25250292712930f2c518828c2),(189,p 0x36db25250292712930f2c418820c2),(94,p 0x1b6d5252812938b24418820c2),(189,p 0x1b655252812938b24418820c2),(377,p 0x1b655252812938b24318818c2),(94,p 0x1b5d5252812938b24318818c2)] ?_
  decide +kernel

theorem step113369 : Forces 14 118 13 [1,4,0,0,9,0,3,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step113370 : Forces 14 118 13 [1,4,12,0,9,0,3,7,11,0,0,6,2] [] Required := by
  refine priced 9999 [(145,p 0x36d98a48a520528e4c831468a41852082902),(580,p 0x36d96a48a520528e4c831468a41852082902),(145,p 0x36d96a48a520528e4c831458a41852082902),(289,p 0x36d96a48a520528e4c831458a41842082102),(580,p 0xd94a5073182108)] ?_
  decide +kernel

theorem step113371 : Forces 14 118 13 [1,4,0,12,9,0,3,7,11,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step113372 : Forces 14 118 13 [1,4,0,0,9,12,3,7,11,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step113373 : Forces 14 118 13 [1,4,0,0,9,0,3,7,11,12,0,6,2] [] Required := by
  refine priced 10001 [(152,p 0x366ad4356916b40b59c992628f2c518828c2),(151,p 0x1b356a1ab48b5a0992628f2c518828c2),(152,p 0x1b356a1ab48b5a0990628f2c518828c2),(303,p 0xd9ab50b5a4990628d2c518828c2),(454,p 0xd9ab50b5a4990628b2c418820c2)] ?_
  decide +kernel

theorem step113374 : Forces 14 118 13 [1,4,0,0,9,0,3,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step66756 : Forces 14 118 12 [1,4,0,0,9,0,3,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step113369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113370⟩, step113371⟩, True.intro⟩, step113372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113373⟩, step113374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113375 : Forces 14 118 13 [1,4,0,0,9,0,3,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113376 : Forces 14 118 13 [1,4,12,0,9,0,3,7,0,11,0,6,2] [] Required := by
  refine priced 9997 [(370,p 0x366ad45ca4a0524e4c831478a41852082902),(741,p 0x366ad45ca4a0524e44831458a41842082102),(370,p 0x366ad454a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step113377 : Forces 14 118 13 [1,4,0,12,9,0,3,7,0,11,0,6,2] [] Required := by
  refine priced 9999 [(370,p 0x366ad46cb4a0524e4c831439882c518828c2),(741,p 0x366ad45ca4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step113378 : Forces 14 118 13 [1,4,0,0,9,12,3,7,0,11,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a2e5250292712930f2c418820c2),(577,p 0xd9ab515292812938d24418820c2),(192,p 0x6cb5a8a9294091c318818c2),(193,p 0x316b1494891c318818c2)] ?_
  decide +kernel

theorem step113379 : Forces 14 118 13 [1,4,0,0,9,0,3,7,12,11,0,6,2] [] Required := by
  refine priced 10001 [(152,p 0x366ad4356916b40b59c992628f2c518828c2),(151,p 0x1b356a1ab48b5a0992628f2c518828c2),(152,p 0x1b356a1ab48b5a0990628f2c518828c2),(303,p 0xd9ab50b5a4990628d2c518828c2),(454,p 0xd9ab50b5a4990628b2c418820c2)] ?_
  decide +kernel

theorem step150565 : Forces 14 118 14 [1,4,0,0,9,0,3,7,0,11,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150566 : Forces 14 118 14 [1,4,13,0,9,0,3,7,0,11,12,6,2] [] Required := by
  refine collision 0 3 10 12 18 ?_
  decide +kernel

theorem step168274 : Forces 14 118 15 [1,4,0,13,9,0,3,7,0,11,12,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168275 : Forces 14 118 15 [1,4,14,13,9,0,3,7,0,11,12,6,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step168276 : Forces 14 118 15 [1,4,0,13,9,14,3,7,0,11,12,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step168277 : Forces 14 118 15 [1,4,0,13,9,0,3,7,14,11,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150567 : Forces 14 118 14 [1,4,0,13,9,0,3,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step168274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168275⟩, True.intro⟩, True.intro⟩, step168276⟩, True.intro⟩, True.intro⟩, step168277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150568 : Forces 14 118 14 [1,4,0,0,9,13,3,7,0,11,12,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step150569 : Forces 14 118 14 [1,4,0,0,9,0,3,7,13,11,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step113380 : Forces 14 118 13 [1,4,0,0,9,0,3,7,0,11,12,6,2] [] Required := by
  refine splitGap ?_ step150565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150566⟩, step150567⟩, True.intro⟩, step150568⟩, True.intro⟩, True.intro⟩, step150569⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66757 : Forces 14 118 12 [1,4,0,0,9,0,3,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step113375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113376⟩, step113377⟩, True.intro⟩, step113378⟩, True.intro⟩, True.intro⟩, step113379⟩, True.intro⟩, step113380⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113381 : Forces 14 118 13 [1,4,0,0,9,0,3,7,0,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113382 : Forces 14 118 13 [1,4,12,0,9,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step150570 : Forces 14 118 14 [1,4,0,12,9,0,3,7,0,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150571 : Forces 14 118 14 [1,4,13,12,9,0,3,7,0,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step150572 : Forces 14 118 14 [1,4,0,12,9,13,3,7,0,0,11,6,2] [] Required := by
  refine priced 16 [(1,p 0x36b94940a49c4a4c2c518828c2),(1,p 0x36b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step168278 : Forces 14 118 15 [1,4,0,12,9,0,3,7,13,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168279 : Forces 14 118 15 [1,4,14,12,9,0,3,7,13,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168280 : Forces 14 118 15 [1,4,0,12,9,14,3,7,13,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168281 : Forces 14 118 15 [1,4,0,12,9,0,3,7,13,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150573 : Forces 14 118 14 [1,4,0,12,9,0,3,7,13,0,11,6,2] [] Required := by
  refine splitGap ?_ step168278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168279⟩, True.intro⟩, True.intro⟩, step168280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168282 : Forces 14 118 15 [1,4,0,12,9,0,3,7,0,13,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168283 : Forces 14 118 15 [1,4,14,12,9,0,3,7,0,13,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168284 : Forces 14 118 15 [1,4,0,12,9,14,3,7,0,13,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168285 : Forces 14 118 15 [1,4,0,12,9,0,3,7,14,13,11,6,2] [] Required := by
  refine collision 6 9 9 11 24 ?_
  decide +kernel

theorem step150574 : Forces 14 118 14 [1,4,0,12,9,0,3,7,0,13,11,6,2] [] Required := by
  refine splitGap ?_ step168282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168283⟩, True.intro⟩, True.intro⟩, step168284⟩, True.intro⟩, True.intro⟩, step168285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113383 : Forces 14 118 13 [1,4,0,12,9,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step150570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150571⟩, True.intro⟩, True.intro⟩, step150572⟩, True.intro⟩, True.intro⟩, step150573⟩, step150574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113384 : Forces 14 118 13 [1,4,0,0,9,12,3,7,0,0,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x6d5292812938d24418820c2),(1,p 0x5d5252812938b1c318818c2)] ?_
  decide +kernel

theorem step113385 : Forces 14 118 13 [1,4,0,0,9,0,3,7,12,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step150575 : Forces 14 118 14 [1,4,0,0,9,0,3,7,0,12,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step150576 : Forces 14 118 14 [1,4,13,0,9,0,3,7,0,12,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step168286 : Forces 14 118 15 [1,4,0,13,9,0,3,7,0,12,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168287 : Forces 14 118 15 [1,4,14,13,9,0,3,7,0,12,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step168288 : Forces 14 118 15 [1,4,0,13,9,14,3,7,0,12,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step168289 : Forces 14 118 15 [1,4,0,13,9,0,3,7,14,12,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150577 : Forces 14 118 14 [1,4,0,13,9,0,3,7,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step168286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168287⟩, True.intro⟩, True.intro⟩, step168288⟩, True.intro⟩, True.intro⟩, step168289⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step150578 : Forces 14 118 14 [1,4,0,0,9,13,3,7,0,12,11,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step150579 : Forces 14 118 14 [1,4,0,0,9,0,3,7,13,12,11,6,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step113386 : Forces 14 118 13 [1,4,0,0,9,0,3,7,0,12,11,6,2] [] Required := by
  refine splitGap ?_ step150575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150576⟩, step150577⟩, True.intro⟩, step150578⟩, True.intro⟩, True.intro⟩, step150579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66758 : Forces 14 118 12 [1,4,0,0,9,0,3,7,0,0,11,6,2] [] Required := by
  refine splitGap ?_ step113381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113382⟩, step113383⟩, True.intro⟩, step113384⟩, True.intro⟩, True.intro⟩, step113385⟩, step113386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35054 : Forces 14 118 11 [1,4,0,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step66752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66753⟩, step66754⟩, True.intro⟩, step66755⟩, True.intro⟩, True.intro⟩, step66756⟩, step66757⟩, step66758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18609 : Forces 14 118 10 [1,4,0,0,9,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step35054
  decide +kernel

theorem step18610 : Forces 14 118 10 [1,4,0,0,0,9,3,7,0,0,0,6,2] [] Required := by
  refine priced 10003 [(133,p 0xdb6d96940a49c524c4d13c618830c2),(399,p 0xdb6b94940a49c524c44f24418820c2),(199,p 0xdb6a94940949c4a4c44f24418820c2),(365,p 0x6db54a4a04a4e3cd24418820c2),(200,p 0x6db5494a04a4e3cd24418820c2),(432,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step18611 : Forces 14 118 10 [1,4,0,0,0,0,3,7,9,0,0,6,2] [] Required := by
  refine priced 100 [(3,p 0xdb66a922d4816a3934cf2c518828c2),(2,p 0xdb65a92294814a39344f2c518828c2),(5,p 0xdb65a92294814a39344d2c418820c2),(2,p 0x36a94a48f2cb24318818c2),(4,p 0xd94a50f2cb1c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step18612 : Forces 14 118 10 [1,4,0,0,0,0,3,7,0,9,0,6,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step66759 : Forces 14 118 12 [1,4,0,0,0,0,3,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step66760 : Forces 14 118 12 [1,4,11,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step113387 : Forces 14 118 13 [1,4,0,11,0,0,3,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step113388 : Forces 14 118 13 [1,4,12,11,0,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150580 : Forces 14 118 14 [1,4,0,11,12,0,3,7,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150581 : Forces 14 118 14 [1,4,13,11,12,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150582 : Forces 14 118 14 [1,4,0,11,12,13,3,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step150583 : Forces 14 118 14 [1,4,0,11,12,0,3,7,13,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step168290 : Forces 14 118 15 [1,4,0,11,12,0,3,7,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168291 : Forces 14 118 15 [1,4,14,11,12,0,3,7,0,13,9,6,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step168292 : Forces 14 118 15 [1,4,0,11,12,14,3,7,0,13,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168293 : Forces 14 118 15 [1,4,0,11,12,0,3,7,14,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150584 : Forces 14 118 14 [1,4,0,11,12,0,3,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step168290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168291⟩, True.intro⟩, True.intro⟩, step168292⟩, True.intro⟩, True.intro⟩, step168293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113389 : Forces 14 118 13 [1,4,0,11,12,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step150580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150581⟩, True.intro⟩, True.intro⟩, step150582⟩, True.intro⟩, True.intro⟩, step150583⟩, step150584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113390 : Forces 14 118 13 [1,4,0,11,0,12,3,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113391 : Forces 14 118 13 [1,4,0,11,0,0,3,7,12,0,9,6,2] [] Required := by
  refine priced 40 [(2,p 0x1b35491aa40c51caa641482c518828c2),(7,p 0x294a1e294a1c318818c2),(1,p 0x52943c529418c6)] ?_
  decide +kernel

theorem step113392 : Forces 14 118 13 [1,4,0,11,0,0,3,7,0,12,9,6,2] [] Required := by
  refine priced 9999 [(189,p 0xd96940b49c9a241482c518828c2),(377,p 0xb94940a49c9a239482c418820c2),(943,p 0xa94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step66761 : Forces 14 118 12 [1,4,0,11,0,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step113387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113388⟩, True.intro⟩, step113389⟩, step113390⟩, True.intro⟩, True.intro⟩, step113391⟩, step113392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113393 : Forces 14 118 13 [1,4,0,0,11,0,3,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step113394 : Forces 14 118 13 [1,4,12,0,11,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step150585 : Forces 14 118 14 [1,4,0,12,11,0,3,7,0,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step150586 : Forces 14 118 14 [1,4,13,12,11,0,3,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step150587 : Forces 14 118 14 [1,4,0,12,11,13,3,7,0,0,9,6,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step150588 : Forces 14 118 14 [1,4,0,12,11,0,3,7,13,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step168294 : Forces 14 118 15 [1,4,0,12,11,0,3,7,0,13,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step168295 : Forces 14 118 15 [1,4,14,12,11,0,3,7,0,13,9,6,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step168296 : Forces 14 118 15 [1,4,0,12,11,14,3,7,0,13,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step168297 : Forces 14 118 15 [1,4,0,12,11,0,3,7,14,13,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step150589 : Forces 14 118 14 [1,4,0,12,11,0,3,7,0,13,9,6,2] [] Required := by
  refine splitGap ?_ step168294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168295⟩, True.intro⟩, True.intro⟩, step168296⟩, True.intro⟩, True.intro⟩, step168297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113395 : Forces 14 118 13 [1,4,0,12,11,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step150585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step150586⟩, True.intro⟩, True.intro⟩, step150587⟩, True.intro⟩, True.intro⟩, step150588⟩, step150589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113396 : Forces 14 118 13 [1,4,0,0,11,12,3,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step113397 : Forces 14 118 13 [1,4,0,0,11,0,3,7,12,0,9,6,2] [] Required := by
  refine priced 9999 [(333,p 0x1b35491aa40c51ca9262912c518828c2),(667,p 0xb52888c628b1c318818c2),(1667,p 0x2d4a0e63091c318818c2)] ?_
  decide +kernel

theorem step113398 : Forces 14 118 13 [1,4,0,0,11,0,3,7,0,12,9,6,2] [] Required := by
  refine priced 4 [(1,p 0xa92940949c88c628b24318818c2)] ?_
  decide +kernel

theorem step66762 : Forces 14 118 12 [1,4,0,0,11,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step113393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113394⟩, step113395⟩, True.intro⟩, step113396⟩, True.intro⟩, True.intro⟩, step113397⟩, step113398⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66763 : Forces 14 118 12 [1,4,0,0,0,11,3,7,0,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b54a4a04a4e3cd24418820c2),(1,p 0xaa64a503491c318818c2),(2,p 0x152529162108)] ?_
  decide +kernel

theorem step66764 : Forces 14 118 12 [1,4,0,0,0,0,3,7,11,0,9,6,2] [] Required := by
  refine priced 9999 [(476,p 0x366a9235481aa3954d12c518828c2),(1905,p 0x14a50f2c91c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step66765 : Forces 14 118 12 [1,4,0,0,0,0,3,7,0,11,9,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1729281493913cb24418820c2),(666,p 0x1525281293913cb24418820c2),(667,p 0x1525281293913cb1c318818c2),(2000,p 0x162108)] ?_
  decide +kernel

theorem step35055 : Forces 14 118 11 [1,4,0,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step66759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step66760⟩, step66761⟩, step66762⟩, step66763⟩, True.intro⟩, True.intro⟩, step66764⟩, step66765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18613 : Forces 14 118 10 [1,4,0,0,0,0,3,7,0,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step35055
  decide +kernel

theorem step9460 : Forces 14 118 9 [1,4,0,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step18606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18607⟩, step18608⟩, step18609⟩, step18610⟩, True.intro⟩, True.intro⟩, step18611⟩, step18612⟩, step18613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3968 : Forces 14 118 8 [1,4,0,0,0,0,3,7,0,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step9460
  decide +kernel

theorem step18614 : Forces 14 118 10 [1,4,0,0,0,0,3,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step35056 : Forces 14 118 11 [1,4,9,0,0,0,3,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a278c41852082902),(2,p 0xdb6529254941c89e68841842082102),(2,p 0x3652944c841c79a2108)] ?_
  decide +kernel

theorem step35057 : Forces 14 118 11 [1,4,9,10,0,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step66766 : Forces 14 118 12 [1,4,9,0,10,0,3,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step66767 : Forces 14 118 12 [1,4,9,11,10,0,3,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step66768 : Forces 14 118 12 [1,4,9,0,10,11,3,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66769 : Forces 14 118 12 [1,4,9,0,10,0,3,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step113399 : Forces 14 118 13 [1,4,9,0,10,0,3,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113400 : Forces 14 118 13 [1,4,9,12,10,0,3,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step183301 : Forces 14 118 17 [1,4,9,0,10,12,3,0,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step183302 : Forces 14 118 17 [1,4,9,16,10,12,3,0,7,11,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step183303 : Forces 14 118 17 [1,4,9,0,10,12,3,16,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step183304 : Forces 14 118 17 [1,4,9,0,10,12,3,0,7,11,16,6,2] [] Required := by
  refine collision 4 6 10 12 22 ?_
  decide +kernel

theorem step177691 : Forces 14 118 16 [1,4,9,0,10,12,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step183301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183303⟩, True.intro⟩, True.intro⟩, step183304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168298 : Forces 14 118 15 [1,4,9,0,10,12,3,0,7,11,0,6,2] [] Required := by
  refine advance 5 7 ?_ step177691
  decide +kernel

theorem step150590 : Forces 14 118 14 [1,4,9,0,10,12,3,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step168298
  decide +kernel

theorem step113401 : Forces 14 118 13 [1,4,9,0,10,12,3,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step150590
  decide +kernel

theorem step113402 : Forces 14 118 13 [1,4,9,0,10,0,3,12,7,11,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a86ad24c731458a41852082902),(666,p 0x365ad444731458841842082102),(1334,p 0x16b5873182108)] ?_
  decide +kernel

theorem step113403 : Forces 14 118 13 [1,4,9,0,10,0,3,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step66770 : Forces 14 118 12 [1,4,9,0,10,0,3,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step113399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113400⟩, True.intro⟩, step113401⟩, True.intro⟩, step113402⟩, True.intro⟩, True.intro⟩, step113403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113404 : Forces 14 118 13 [1,4,9,0,10,0,3,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step113405 : Forces 14 118 13 [1,4,9,12,10,0,3,0,7,0,11,6,2] [] Required := by
  refine priced 5000 [(769,p 0xd96a493250722398a),(385,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step113406 : Forces 14 118 13 [1,4,9,0,10,12,3,0,7,0,11,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step113407 : Forces 14 118 13 [1,4,9,0,10,0,3,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step113408 : Forces 14 118 13 [1,4,9,0,10,0,3,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step66771 : Forces 14 118 12 [1,4,9,0,10,0,3,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step113404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113405⟩, True.intro⟩, step113406⟩, True.intro⟩, step113407⟩, True.intro⟩, step113408⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35058 : Forces 14 118 11 [1,4,9,0,10,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step66766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66767⟩, True.intro⟩, step66768⟩, True.intro⟩, step66769⟩, True.intro⟩, step66770⟩, step66771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35059 : Forces 14 118 11 [1,4,9,0,0,10,3,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step35060 : Forces 14 118 11 [1,4,9,0,0,0,3,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step66772 : Forces 14 118 12 [1,4,9,0,0,0,3,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c9a278c41852082902),(2,p 0x366ad454941c89e68841842082102),(2,p 0x6ad64c841c79a2108)] ?_
  decide +kernel

theorem step66773 : Forces 14 118 12 [1,4,9,11,0,0,3,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4d11ca40a51852882942),(715,p 0x3662d44c941c89e2948)] ?_
  decide +kernel

theorem step113409 : Forces 14 118 13 [1,4,9,0,11,0,3,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step113410 : Forces 14 118 13 [1,4,9,12,11,0,3,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x366ad435692a520e4c83143988),(715,p 0xd98b513250722398a)] ?_
  decide +kernel

theorem step113411 : Forces 14 118 13 [1,4,9,0,11,12,3,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab495290712830841478a41852082902),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step113412 : Forces 14 118 13 [1,4,9,0,11,0,3,12,7,10,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a86ad24c731458a41852082902),(666,p 0x365ad444731458841842082102),(1334,p 0x16b5873182108)] ?_
  decide +kernel

theorem step113413 : Forces 14 118 13 [1,4,9,0,11,0,3,0,7,10,12,6,2] [] Required := by
  refine priced 13 [(1,p 0x2a520e4c831478a41852082902),(1,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step66774 : Forces 14 118 12 [1,4,9,0,11,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step113409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step113410⟩, True.intro⟩, step113411⟩, True.intro⟩, step113412⟩, True.intro⟩, True.intro⟩, step113413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66775 : Forces 14 118 12 [1,4,9,0,0,11,3,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step66776 : Forces 14 118 12 [1,4,9,0,0,0,3,11,7,10,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step66777 : Forces 14 118 12 [1,4,9,0,0,0,3,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step35061 : Forces 14 118 11 [1,4,9,0,0,0,3,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step66772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step66773⟩, step66774⟩, step66775⟩, True.intro⟩, step66776⟩, True.intro⟩, True.intro⟩, step66777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35062 : Forces 14 118 11 [1,4,9,0,0,0,3,0,7,0,10,6,2] [] Required := by
  refine priced 11 [(1,p 0x365a924c941c89e58841842082102),(1,p 0x2e52924c941c79e58841842082102),(1,p 0x2a529244841c7962108)] ?_
  decide +kernel

theorem step18615 : Forces 14 118 10 [1,4,9,0,0,0,3,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step35056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35057⟩, step35058⟩, step35059⟩, True.intro⟩, step35060⟩, True.intro⟩, step35061⟩, step35062⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118

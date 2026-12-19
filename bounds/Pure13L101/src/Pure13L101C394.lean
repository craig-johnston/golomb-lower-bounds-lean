import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5666 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step27550 : Forces 13 101 9 [1,6,0,5,0,0,2,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step27551 : Forces 13 101 9 [1,6,8,5,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step27552 : Forces 13 101 9 [1,6,0,5,8,0,2,0,0,4,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27553 : Forces 13 101 9 [1,6,0,5,0,8,2,0,0,4,0,3] [] Required := by
  refine priced 10001 [(412,p 0x64c5a8caa520e21062239482c418820c2),(825,p 0x64c5a8caa4a0e21061e394824418820c2),(103,p 0x64c5a8ba64a0e21061e394824418820c2),(206,p 0x64c5a8aa2420e21061e294824418820c2),(310,p 0x64c5a8890838529418c6)] ?_
  decide +kernel

theorem step59376 : Forces 13 101 10 [1,6,0,5,0,0,2,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step59377 : Forces 13 101 10 [1,6,9,5,0,0,2,8,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step59378 : Forces 13 101 10 [1,6,0,5,9,0,2,8,0,4,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59379 : Forces 13 101 10 [1,6,0,5,0,9,2,8,0,4,0,3] [] Required := by
  refine priced 9999 [(227,p 0x3262d464c4a0624e2d262641483c718838c2),(455,p 0x3262d464a4a0524e25262239482c418820c2),(568,p 0x19316a2a4a5025271e294824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step59380 : Forces 13 101 10 [1,6,0,5,0,0,2,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step179309 : Forces 13 101 12 [1,6,0,5,0,0,2,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step179310 : Forces 13 101 12 [1,6,11,5,0,0,2,8,0,4,9,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step179311 : Forces 13 101 12 [1,6,0,5,11,0,2,8,0,4,9,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step179312 : Forces 13 101 12 [1,6,0,5,0,11,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179313 : Forces 13 101 12 [1,6,0,5,0,0,2,8,11,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111767 : Forces 13 101 11 [1,6,0,5,0,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step179309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179310⟩, True.intro⟩, step179311⟩, step179312⟩, True.intro⟩, True.intro⟩, step179313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59381 : Forces 13 101 10 [1,6,0,5,0,0,2,8,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step111767
  decide +kernel

theorem step27554 : Forces 13 101 9 [1,6,0,5,0,0,2,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step59376 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59377⟩, True.intro⟩, step59378⟩, step59379⟩, True.intro⟩, True.intro⟩, step59380⟩, True.intro⟩, step59381⟩, True.intro⟩
  decide +kernel

theorem step27555 : Forces 13 101 9 [1,6,0,5,0,0,2,0,8,4,0,3] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step59382 : Forces 13 101 10 [1,6,0,5,0,0,2,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59383 : Forces 13 101 10 [1,6,9,5,0,0,2,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step59384 : Forces 13 101 10 [1,6,0,5,9,0,2,0,0,4,8,3] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831439882c518828c2),(1,p 0x2a890838731818c6)] ?_
  decide +kernel

theorem step59385 : Forces 13 101 10 [1,6,0,5,0,9,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59386 : Forces 13 101 10 [1,6,0,5,0,0,2,9,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59387 : Forces 13 101 10 [1,6,0,5,0,0,2,0,9,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27556 : Forces 13 101 9 [1,6,0,5,0,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step59382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59383⟩, True.intro⟩, step59384⟩, step59385⟩, True.intro⟩, step59386⟩, step59387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12616 : Forces 13 101 8 [1,6,0,5,0,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step27550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27551⟩, True.intro⟩, step27552⟩, step27553⟩, True.intro⟩, step27554⟩, step27555⟩, True.intro⟩, step27556⟩, True.intro⟩
  decide +kernel

theorem step5667 : Forces 13 101 7 [1,6,0,5,0,0,2,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12616
  decide +kernel

theorem step5668 : Forces 13 101 7 [1,0,6,5,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(219,p 0xc98b51964c41caa241481ca3162882),(395,p 0xc98b51954a41c89e39481ca3162882),(175,p 0xc98b51954a41c89e314814a3122082),(88,p 0xc98b51954a41c89e294814a3122082),(176,p 0x64c5a8ca64a0e44f14a4122082),(614,p 0x19316a26890838f14a50e1882)] ?_
  decide +kernel

theorem step5669 : Forces 13 101 7 [1,0,0,5,6,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b51964c41c99062883107962882),(770,p 0xc98b51954a41c89062873105962882),(128,p 0xc98b51944841c78e628731048a1082),(769,p 0x316b0a1082)] ?_
  decide +kernel

theorem step5670 : Forces 13 101 7 [1,0,0,5,0,6,2,0,0,4,0,3] [] Required := by
  refine priced 10001 [(469,p 0xc98b51954a41c4a0c4472905922082),(859,p 0xc98b5194c941c420c3c72904922082),(78,p 0xc98b5154c941c420c3c72904922082),(156,p 0xc98b51544841c420c3c52904922082),(157,p 0x64c5a8890838841838a1082),(156,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step5671 : Forces 13 101 7 [1,0,0,5,0,0,2,6,0,4,0,3] [] Required := by
  refine priced 10004 [(326,p 0xc98b51931281893954482907962882),(46,p 0xc98b51931281693934482907962882),(326,p 0xc98b51931281693934482906962882),(325,p 0x64c5a8a9294112c52904922082),(47,p 0xc98b5112c529048e1882),(256,p 0xc98b50f2c529048a1082),(883,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5672 : Forces 13 101 7 [1,0,0,5,0,0,2,0,6,4,0,3] [] Required := by
  refine priced 7 [(1,p 0xc98b50c5a4a9483913c72905922082)] ?_
  decide +kernel

theorem step5673 : Forces 13 101 7 [1,0,0,5,0,0,2,0,0,4,6,3] [] Required := by
  refine priced 10000 [(1111,p 0x32a9483913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step2147 : Forces 13 101 6 [1,0,0,5,0,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step5666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5667⟩, step5668⟩, True.intro⟩, step5669⟩, step5670⟩, True.intro⟩, step5671⟩, step5672⟩, True.intro⟩, step5673⟩, True.intro⟩
  decide +kernel

theorem step5674 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839320c51e5962882),(1,p 0x19316a3299283911cc51a4922082),(1,p 0x19316a26990838f18c51638e1882)] ?_
  decide +kernel

theorem step27557 : Forces 13 101 9 [1,6,0,0,5,0,2,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27558 : Forces 13 101 9 [1,6,8,0,5,0,2,0,0,4,0,3] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142108),(1,p 0x19316a2a89083873182108)] ?_
  decide +kernel

theorem step27559 : Forces 13 101 9 [1,6,0,8,5,0,2,0,0,4,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27560 : Forces 13 101 9 [1,6,0,0,5,8,2,0,0,4,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step59388 : Forces 13 101 10 [1,6,0,0,5,0,2,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step59389 : Forces 13 101 10 [1,6,9,0,5,0,2,8,0,4,0,3] [] Required := by
  refine priced 40 [(3,p 0x3262d464a4a0524e44831478a41852082902),(1,p 0x3262d464a4a0524e44831458a41842082102),(2,p 0x3262d45494a04a4e4473142908),(8,p 0x5ad6)] ?_
  decide +kernel

theorem step59390 : Forces 13 101 10 [1,6,0,9,5,0,2,8,0,4,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59391 : Forces 13 101 10 [1,6,0,0,5,9,2,8,0,4,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x19316a2e5250292712930f2c418820c2),(589,p 0x192d6a1294891c318818c2)] ?_
  decide +kernel

theorem step59392 : Forces 13 101 10 [1,6,0,0,5,0,2,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step179314 : Forces 13 101 12 [1,6,0,0,5,0,2,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step407777 : Forces 13 101 15 [1,6,11,0,5,0,2,8,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407778 : Forces 13 101 15 [1,6,11,14,5,0,2,8,0,4,9,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step407779 : Forces 13 101 15 [1,6,11,0,5,14,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407780 : Forces 13 101 15 [1,6,11,0,5,0,2,8,14,4,9,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step356768 : Forces 13 101 14 [1,6,11,0,5,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step407777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407778⟩, True.intro⟩, step407779⟩, True.intro⟩, True.intro⟩, step407780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267168 : Forces 13 101 13 [1,6,11,0,5,0,2,8,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step356768
  decide +kernel

theorem step179315 : Forces 13 101 12 [1,6,11,0,5,0,2,8,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step267168
  decide +kernel

theorem step179316 : Forces 13 101 12 [1,6,0,11,5,0,2,8,0,4,9,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step179317 : Forces 13 101 12 [1,6,0,0,5,11,2,8,0,4,9,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step179318 : Forces 13 101 12 [1,6,0,0,5,0,2,8,11,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111768 : Forces 13 101 11 [1,6,0,0,5,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step179314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179315⟩, step179316⟩, True.intro⟩, step179317⟩, True.intro⟩, True.intro⟩, step179318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59393 : Forces 13 101 10 [1,6,0,0,5,0,2,8,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step111768
  decide +kernel

theorem step27561 : Forces 13 101 9 [1,6,0,0,5,0,2,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step59388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59389⟩, step59390⟩, True.intro⟩, step59391⟩, True.intro⟩, True.intro⟩, step59392⟩, True.intro⟩, step59393⟩, True.intro⟩
  decide +kernel

theorem step27562 : Forces 13 101 9 [1,6,0,0,5,0,2,0,8,4,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59394 : Forces 13 101 10 [1,6,0,0,5,0,2,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59395 : Forces 13 101 10 [1,6,9,0,5,0,2,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step59396 : Forces 13 101 10 [1,6,0,9,5,0,2,0,0,4,8,3] [] Required := by
  refine priced 10000 [(143,p 0xcb2620e4c9314418834518828c2),(928,p 0xcaa520e44831439882c518828c2),(215,p 0xaa2420e3c731418c6),(143,p 0x4a52)] ?_
  decide +kernel

theorem step59397 : Forces 13 101 10 [1,6,0,0,5,9,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59398 : Forces 13 101 10 [1,6,0,0,5,0,2,9,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59399 : Forces 13 101 10 [1,6,0,0,5,0,2,0,9,4,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27563 : Forces 13 101 9 [1,6,0,0,5,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step59394 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59395⟩, step59396⟩, True.intro⟩, step59397⟩, True.intro⟩, step59398⟩, step59399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12617 : Forces 13 101 8 [1,6,0,0,5,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step27557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27558⟩, step27559⟩, True.intro⟩, step27560⟩, True.intro⟩, step27561⟩, step27562⟩, True.intro⟩, step27563⟩, True.intro⟩
  decide +kernel

theorem step5675 : Forces 13 101 7 [1,6,0,0,5,0,2,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step12617
  decide +kernel

theorem step5676 : Forces 13 101 7 [1,0,6,0,5,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step5677 : Forces 13 101 7 [1,0,0,6,5,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(256,p 0xc98b51964c41c99062883107962882),(770,p 0xc98b51954a41c89062873105962882),(128,p 0xc98b51944841c78e628731048a1082),(769,p 0x316b0a1082)] ?_
  decide +kernel

theorem step5678 : Forces 13 101 7 [1,0,0,0,5,6,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(312,p 0xc98b51964c41c620c2d052279e3882),(33,p 0xc98b5194c941c420c21052279e3882),(312,p 0x64c5a8ca64a0e21061a4922082),(33,p 0x64c5a8ca6420e21061a4922082),(919,p 0x3262d455121071238e1882)] ?_
  decide +kernel

theorem step5679 : Forces 13 101 7 [1,0,0,0,5,0,2,6,0,4,0,3] [] Required := by
  refine priced 10004 [(91,p 0xc98b519312818939528c5227962882),(548,p 0xc98b519312818939320c5227962882),(92,p 0xc98b519312818939320c5225962882),(228,p 0x19316a1294911cc51648e1882),(548,p 0xc5ac38a1082),(685,p 0xb5ac38a1082)] ?_
  decide +kernel

theorem step5680 : Forces 13 101 7 [1,0,0,0,5,0,2,0,6,4,0,3] [] Required := by
  refine priced 10002 [(381,p 0xc98b50c5a4c98839528c51e7962882),(238,p 0xc98b50c5a4a94838f1cc51e5962882),(79,p 0xc98b50c5a4a94838f1cc51658e1882),(635,p 0xc98b50c5a4990838f1cc51658e1882),(96,p 0x3262d42d6910840f1cc51638a1082)] ?_
  decide +kernel

theorem step12618 : Forces 13 101 8 [1,0,0,0,5,0,2,0,0,4,6,3] [7] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step179319 : Forces 13 101 12 [1,7,0,0,5,0,2,0,0,4,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step179320 : Forces 13 101 12 [1,7,11,0,5,0,2,0,0,4,6,3] [] Required := by
  refine priced 16 [(1,p 0xcb2620e44831478a41852082902),(2,p 0x2a890838f1cc5162106)] ?_
  decide +kernel

theorem step267169 : Forces 13 101 13 [1,7,0,11,5,0,2,0,0,4,6,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267170 : Forces 13 101 13 [1,7,12,11,5,0,2,0,0,4,6,3] [] Required := by
  refine priced 20 [(2,p 0xcae520e4483143988),(1,p 0x55121071e398a)] ?_
  decide +kernel

theorem step267171 : Forces 13 101 13 [1,7,0,11,5,12,2,0,0,4,6,3] [] Required := by
  refine priced 10000 [(3333,p 0x1544841c420c1c318818c2),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step267172 : Forces 13 101 13 [1,7,0,11,5,0,2,12,0,4,6,3] [] Required := by
  refine priced 9998 [(714,p 0x64c4a05a4e44831439882c518828c2),(2143,p 0x12948731818c6)] ?_
  decide +kernel

theorem step267173 : Forces 13 101 13 [1,7,0,11,5,0,2,0,12,4,6,3] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step179321 : Forces 13 101 12 [1,7,0,11,5,0,2,0,0,4,6,3] [] Required := by
  refine splitGap ?_ step267169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267170⟩, True.intro⟩, True.intro⟩, step267171⟩, True.intro⟩, step267172⟩, step267173⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179322 : Forces 13 101 12 [1,7,0,0,5,11,2,0,0,4,6,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step179323 : Forces 13 101 12 [1,7,0,0,5,0,2,11,0,4,6,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step179324 : Forces 13 101 12 [1,7,0,0,5,0,2,0,11,4,6,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1666,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step111769 : Forces 13 101 11 [1,7,0,0,5,0,2,0,0,4,6,3] [] Required := by
  refine splitGap ?_ step179319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179320⟩, step179321⟩, True.intro⟩, step179322⟩, True.intro⟩, step179323⟩, step179324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59400 : Forces 13 101 10 [1,7,0,0,5,0,2,0,0,4,6,3] [] Required := by
  refine advance 9 11 ?_ step111769
  decide +kernel

theorem step27564 : Forces 13 101 9 [1,7,0,0,5,0,2,0,0,4,6,3] [] Required := by
  refine advance 10 12 ?_ step59400
  decide +kernel

theorem step12619 : Forces 13 101 8 [1,7,0,0,5,0,2,0,0,4,6,3] [] Required := by
  refine advance 0 2 ?_ step27564
  decide +kernel

theorem step12620 : Forces 13 101 8 [1,0,7,0,5,0,2,0,0,4,6,3] [] Required := by
  refine priced 10000 [(714,p 0x1964b41c890628f1483162882),(715,p 0x1544841c78e628b10830e1882),(357,p 0x55121071e398a14840e1882)] ?_
  decide +kernel

theorem step12621 : Forces 13 101 8 [1,0,0,7,5,0,2,0,0,4,6,3] [] Required := by
  refine priced 10002 [(154,p 0x1964c41c99062873105962882),(923,p 0x1954a41c89062873105962882),(308,p 0xaa2420e3c731438a1082)] ?_
  decide +kernel

theorem step12622 : Forces 13 101 8 [1,0,0,0,5,7,2,0,0,4,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12623 : Forces 13 101 8 [1,0,0,0,5,0,2,7,0,4,6,3] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step12624 : Forces 13 101 8 [1,0,0,0,5,0,2,0,7,4,6,3] [] Required := by
  refine priced 10002 [(387,p 0xc98839320c51e7962882),(331,p 0xa92838f1cc51e5922082),(111,p 0x990838f1cc51638e1882),(994,p 0x990838f18c51638e1882),(111,p 0xf18c51638a1082),(138,p 0x14840a1082)] ?_
  decide +kernel

theorem step5681 : Forces 13 101 7 [1,0,0,0,5,0,2,0,0,4,6,3] [] Required := by
  refine splitGap ?_ step12618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12619⟩, step12620⟩, step12621⟩, True.intro⟩, step12622⟩, True.intro⟩, step12623⟩, step12624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2148 : Forces 13 101 6 [1,0,0,0,5,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step5674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5675⟩, step5676⟩, step5677⟩, True.intro⟩, step5678⟩, True.intro⟩, step5679⟩, step5680⟩, True.intro⟩, step5681⟩, True.intro⟩
  decide +kernel

theorem step2149 : Forces 13 101 6 [1,0,0,0,0,5,2,0,0,4,0,3] [] Required := by
  refine priced 10000 [(57,p 0x19316a32c98838c418aa289e3882),(113,p 0x19316a32c94838a41889e4922082),(341,p 0x19316a32a92838841889e4922082),(682,p 0x19316a32992838841879a4922082),(568,p 0x19316a2a890838841879648e1882),(114,p 0xa1082)] ?_
  decide +kernel

theorem step2150 : Forces 13 101 6 [1,0,0,0,0,0,2,5,0,4,0,3] [] Required := by
  refine priced 10004 [(234,p 0x19316a32625031272a8a27962882),(196,p 0x19316a32625031272a89e5962882),(664,p 0x19316a2a52502927228965922082),(1015,p 0x192d6a1a59238a1082)] ?_
  decide +kernel

theorem step2151 : Forces 13 101 6 [1,0,0,0,0,0,2,0,5,4,0,3] [] Required := by
  refine priced 10002 [(254,p 0x19316a18b49931072a99e7962882),(355,p 0x19316a18b49529072279e5922082),(76,p 0x19316a18b49529071e79e5922082),(356,p 0x19316a18b49325071e79a4922082),(456,p 0x19316a18b49325071e79648e1882),(77,p 0x3c529438e1882)] ?_
  decide +kernel

theorem step5682 : Forces 13 101 7 [1,0,0,0,0,0,2,0,0,4,5,3] [6] Required := by
  refine priced 18 [(1,p 0x65925072689e5962882),(1,p 0x65325072279a4922082),(1,p 0x4d321071e69638e1882)] ?_
  decide +kernel

theorem step5683 : Forces 13 101 7 [1,6,0,0,0,0,2,0,0,4,5,3] [] Required := by
  refine priced 10001 [(833,p 0x2e890838f2cb24318818c2),(834,p 0x2a890838f2cb24318818c2),(2500,p 0x55121071e59218c6),(833,p 0x4d121071e59218c6),(1667,p 0x162108),(1666,p 0x294a)] ?_
  decide +kernel

theorem step5684 : Forces 13 101 7 [1,0,6,0,0,0,2,0,0,4,5,3] [] Required := by
  refine priced 10000 [(392,p 0x32c98839344f1c83162882),(294,p 0x3299283913cb1483122082),(294,p 0x3299283913cb14830e1882),(393,p 0x2a890838f3cb10830e1882),(588,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step5685 : Forces 13 101 7 [1,0,0,6,0,0,2,0,0,4,5,3] [] Required := by
  refine priced 10000 [(1111,p 0x32a9483913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step5686 : Forces 13 101 7 [1,0,0,0,6,0,2,0,0,4,5,3] [] Required := by
  refine priced 10004 [(556,p 0x32c98839120c51e5962882),(555,p 0x2e890838f1cc51648e1882),(556,p 0x2a890838f1cc51648e1882),(555,p 0x9a2420e1cc61638a1082)] ?_
  decide +kernel

theorem step5687 : Forces 13 101 7 [1,0,0,0,0,6,2,0,0,4,5,3] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5688 : Forces 13 101 7 [1,0,0,0,0,0,2,6,0,4,5,3] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step5689 : Forces 13 101 7 [1,0,0,0,0,0,2,0,6,4,5,3] [] Required := by
  refine priced 10000 [(294,p 0x1931072a79e5922082),(235,p 0x1525071e79658e1882),(353,p 0x1325071e79658e1882),(236,p 0x1325071e69648e1882),(647,p 0x1321071e69648e1882),(235,p 0x1321071e59648a1082),(59,p 0x1e59648a1082),(882,p 0x1e59638a1082)] ?_
  decide +kernel

theorem step2152 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,4,5,3] [] Required := by
  refine splitGap ?_ step5682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5683⟩, step5684⟩, step5685⟩, step5686⟩, step5687⟩, True.intro⟩, step5688⟩, step5689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2153 : Forces 13 101 6 [1,0,0,0,0,0,2,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x1965925072689e5962882),(1,p 0x1965325072279a4922082),(1,p 0x194d321071e69638e1882)] ?_
  decide +kernel

theorem step27565 : Forces 13 101 9 [1,5,0,0,0,0,2,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step59401 : Forces 13 101 10 [1,5,8,0,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a278a41852082902),(1,p 0x6594c941c89e68841842082102),(1,p 0x6534c841c79a2908)] ?_
  decide +kernel

theorem step59402 : Forces 13 101 10 [1,5,8,9,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step111770 : Forces 13 101 11 [1,5,8,0,9,0,2,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step111771 : Forces 13 101 11 [1,5,8,10,9,0,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step111772 : Forces 13 101 11 [1,5,8,0,9,10,2,0,0,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step111773 : Forces 13 101 11 [1,5,8,0,9,0,2,10,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xa9294873182108),(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step179325 : Forces 13 101 12 [1,5,8,0,9,0,2,0,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179326 : Forces 13 101 12 [1,5,8,11,9,0,2,0,10,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step179327 : Forces 13 101 12 [1,5,8,0,9,11,2,0,10,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179328 : Forces 13 101 12 [1,5,8,0,9,0,2,11,10,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179329 : Forces 13 101 12 [1,5,8,0,9,0,2,0,10,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111774 : Forces 13 101 11 [1,5,8,0,9,0,2,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step179325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179326⟩, True.intro⟩, step179327⟩, True.intro⟩, step179328⟩, True.intro⟩, step179329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111775 : Forces 13 101 11 [1,5,8,0,9,0,2,0,0,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step59403 : Forces 13 101 10 [1,5,8,0,9,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step111770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111771⟩, True.intro⟩, step111772⟩, True.intro⟩, step111773⟩, step111774⟩, step111775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59404 : Forces 13 101 10 [1,5,8,0,0,9,2,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x32ba64a0e21061e58841842082102),(1428,p 0x154d121071a2108),(1429,p 0x152529162108)] ?_
  decide +kernel

theorem step59405 : Forces 13 101 10 [1,5,8,0,0,0,2,9,0,0,4,3] [] Required := by
  refine priced 2 [(1,p 0x5494a47962108),(1,p 0x152529162108)] ?_
  decide +kernel

theorem step111776 : Forces 13 101 11 [1,5,8,0,0,0,2,0,9,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step111777 : Forces 13 101 11 [1,5,8,10,0,0,2,0,9,0,4,3] [] Required := by
  refine priced 5 [(1,p 0x64b52499283913c52902946)] ?_
  decide +kernel

theorem step179330 : Forces 13 101 12 [1,5,8,0,10,0,2,0,9,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step179331 : Forces 13 101 12 [1,5,8,11,10,0,2,0,9,0,4,3] [] Required := by
  refine priced 5 [(1,p 0xc96a493250722398a)] ?_
  decide +kernel

theorem step179332 : Forces 13 101 12 [1,5,8,0,10,11,2,0,9,0,4,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step179333 : Forces 13 101 12 [1,5,8,0,10,0,2,11,9,0,4,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step179334 : Forces 13 101 12 [1,5,8,0,10,0,2,0,9,11,4,3] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step111778 : Forces 13 101 11 [1,5,8,0,10,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step179330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179331⟩, True.intro⟩, step179332⟩, True.intro⟩, step179333⟩, True.intro⟩, step179334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111779 : Forces 13 101 11 [1,5,8,0,0,10,2,0,9,0,4,3] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step111780 : Forces 13 101 11 [1,5,8,0,0,0,2,10,9,0,4,3] [] Required := by
  refine priced 2 [(1,p 0xa5287962108),(1,p 0x294a162108)] ?_
  decide +kernel

theorem step111781 : Forces 13 101 11 [1,5,8,0,0,0,2,0,9,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step59406 : Forces 13 101 10 [1,5,8,0,0,0,2,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step111776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111777⟩, step111778⟩, step111779⟩, True.intro⟩, step111780⟩, True.intro⟩, step111781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59407 : Forces 13 101 10 [1,5,8,0,0,0,2,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step27566 : Forces 13 101 9 [1,5,8,0,0,0,2,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step59401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59402⟩, step59403⟩, step59404⟩, True.intro⟩, step59405⟩, step59406⟩, step59407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59408 : Forces 13 101 10 [1,5,0,8,0,0,2,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59409 : Forces 13 101 10 [1,5,9,8,0,0,2,0,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8302 : Forces 13 101 7 [1,0,0,0,0,0,5,3,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step82784 : Forces 13 101 10 [1,6,0,0,0,0,5,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step143544 : Forces 13 101 11 [1,6,9,0,0,0,5,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step143545 : Forces 13 101 11 [1,6,9,10,0,0,5,3,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step221397 : Forces 13 101 12 [1,6,9,0,10,0,5,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221398 : Forces 13 101 12 [1,6,9,11,10,0,5,3,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a5250252722398a)] ?_
  decide +kernel

theorem step221399 : Forces 13 101 12 [1,6,9,0,10,11,5,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step221400 : Forces 13 101 12 [1,6,9,0,10,0,5,3,11,4,0,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step221401 : Forces 13 101 12 [1,6,9,0,10,0,5,3,0,4,11,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143546 : Forces 13 101 11 [1,6,9,0,10,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221398⟩, True.intro⟩, step221399⟩, True.intro⟩, True.intro⟩, step221400⟩, True.intro⟩, step221401⟩, True.intro⟩
  decide +kernel

theorem step143547 : Forces 13 101 11 [1,6,9,0,0,10,5,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step143548 : Forces 13 101 11 [1,6,9,0,0,0,5,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a278a41852082902),(1,p 0xc98b50c5a489e68841842082102),(1,p 0x64c5a879a2908)] ?_
  decide +kernel

theorem step143549 : Forces 13 101 11 [1,6,9,0,0,0,5,3,0,4,10,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step82785 : Forces 13 101 10 [1,6,9,0,0,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143545⟩, step143546⟩, step143547⟩, True.intro⟩, True.intro⟩, step143548⟩, True.intro⟩, step143549⟩, True.intro⟩
  decide +kernel

theorem step143550 : Forces 13 101 11 [1,6,0,9,0,0,5,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step143551 : Forces 13 101 11 [1,6,10,9,0,0,5,3,0,4,0,2] [] Required := by
  refine priced 5 [(1,p 0xc98b51529281293913c52902946)] ?_
  decide +kernel

theorem step221402 : Forces 13 101 12 [1,6,0,9,10,0,5,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221403 : Forces 13 101 12 [1,6,11,9,10,0,5,3,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221404 : Forces 13 101 12 [1,6,0,9,10,11,5,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step221405 : Forces 13 101 12 [1,6,0,9,10,0,5,3,11,4,0,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step314617 : Forces 13 101 13 [1,6,0,9,10,0,5,3,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314618 : Forces 13 101 13 [1,6,12,9,10,0,5,3,0,4,11,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step314619 : Forces 13 101 13 [1,6,0,9,10,12,5,3,0,4,11,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step314620 : Forces 13 101 13 [1,6,0,9,10,0,5,3,12,4,11,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221406 : Forces 13 101 12 [1,6,0,9,10,0,5,3,0,4,11,2] [] Required := by
  refine splitGap ?_ step314617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314618⟩, True.intro⟩, True.intro⟩, step314619⟩, True.intro⟩, True.intro⟩, step314620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143552 : Forces 13 101 11 [1,6,0,9,10,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221403⟩, True.intro⟩, True.intro⟩, step221404⟩, True.intro⟩, True.intro⟩, step221405⟩, True.intro⟩, step221406⟩, True.intro⟩
  decide +kernel

theorem step221407 : Forces 13 101 12 [1,6,0,9,0,10,5,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step221408 : Forces 13 101 12 [1,6,11,9,0,10,5,3,0,4,0,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step221409 : Forces 13 101 12 [1,6,0,9,11,10,5,3,0,4,0,2] [] Required := by
  refine priced 10005 [(455,p 0x64c5a8c98940a49c524c34518828c2),(909,p 0x3262d454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step221410 : Forces 13 101 12 [1,6,0,9,0,10,5,3,11,4,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step221411 : Forces 13 101 12 [1,6,0,9,0,10,5,3,0,4,11,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step143553 : Forces 13 101 11 [1,6,0,9,0,10,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221408⟩, True.intro⟩, step221409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221410⟩, True.intro⟩, step221411⟩, True.intro⟩
  decide +kernel

theorem step143554 : Forces 13 101 11 [1,6,0,9,0,0,5,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step221412 : Forces 13 101 12 [1,6,0,9,0,0,5,3,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221413 : Forces 13 101 12 [1,6,11,9,0,0,5,3,0,4,10,2] [] Required := by
  refine priced 10000 [(1818,p 0xa94940949c89a2948),(909,p 0x94a48962948),(2728,p 0x294a)] ?_
  decide +kernel

theorem step221414 : Forces 13 101 12 [1,6,0,9,11,0,5,3,0,4,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6),(769,p 0x18c6)] ?_
  decide +kernel

theorem step221415 : Forces 13 101 12 [1,6,0,9,0,11,5,3,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221416 : Forces 13 101 12 [1,6,0,9,0,0,5,3,11,4,10,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143555 : Forces 13 101 11 [1,6,0,9,0,0,5,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step221412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221413⟩, True.intro⟩, step221414⟩, step221415⟩, True.intro⟩, True.intro⟩, step221416⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82786 : Forces 13 101 10 [1,6,0,9,0,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143551⟩, True.intro⟩, step143552⟩, step143553⟩, True.intro⟩, True.intro⟩, step143554⟩, True.intro⟩, step143555⟩, True.intro⟩
  decide +kernel

theorem step143556 : Forces 13 101 11 [1,6,0,0,9,0,5,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step221417 : Forces 13 101 12 [1,6,10,0,9,0,5,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step221418 : Forces 13 101 12 [1,6,10,11,9,0,5,3,0,4,0,2] [] Required := by
  refine priced 6 [(1,p 0x19316a2a5250292722418a)] ?_
  decide +kernel

theorem step221419 : Forces 13 101 12 [1,6,10,0,9,11,5,3,0,4,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step221420 : Forces 13 101 12 [1,6,10,0,9,0,5,3,11,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step221421 : Forces 13 101 12 [1,6,10,0,9,0,5,3,0,4,11,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step143557 : Forces 13 101 11 [1,6,10,0,9,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221418⟩, True.intro⟩, step221419⟩, True.intro⟩, True.intro⟩, step221420⟩, True.intro⟩, step221421⟩, True.intro⟩
  decide +kernel

theorem step221422 : Forces 13 101 12 [1,6,0,10,9,0,5,3,0,4,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step221423 : Forces 13 101 12 [1,6,11,10,9,0,5,3,0,4,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464a4a0524e4483143988),(689,p 0x3262d464a4a0524e4483143188),(345,p 0x3262d454a4a04a4e4483143188)] ?_
  decide +kernel

theorem step221424 : Forces 13 101 12 [1,6,0,10,9,11,5,3,0,4,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step221425 : Forces 13 101 12 [1,6,0,10,9,0,5,3,11,4,0,2] [] Required := by
  refine collision 3 5 6 9 19 ?_
  decide +kernel

theorem step314621 : Forces 13 101 13 [1,6,0,10,9,0,5,3,0,4,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step314622 : Forces 13 101 13 [1,6,12,10,9,0,5,3,0,4,11,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step314623 : Forces 13 101 13 [1,6,0,10,9,12,5,3,0,4,11,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step314624 : Forces 13 101 13 [1,6,0,10,9,0,5,3,12,4,11,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step221426 : Forces 13 101 12 [1,6,0,10,9,0,5,3,0,4,11,2] [] Required := by
  refine splitGap ?_ step314621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314622⟩, True.intro⟩, True.intro⟩, step314623⟩, True.intro⟩, True.intro⟩, step314624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143558 : Forces 13 101 11 [1,6,0,10,9,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step221422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221423⟩, True.intro⟩, True.intro⟩, step221424⟩, True.intro⟩, True.intro⟩, step221425⟩, True.intro⟩, step221426⟩, True.intro⟩
  decide +kernel

theorem step143559 : Forces 13 101 11 [1,6,0,0,9,10,5,3,0,4,0,2] [] Required := by
  refine priced 9993 [(265,p 0x3262d464c4a0624e312614929344818840c2),(177,p 0x3262d464c4a0624e292612929134518828c2),(1151,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step143560 : Forces 13 101 11 [1,6,0,0,9,0,5,3,10,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step221427 : Forces 13 101 12 [1,6,0,0,9,0,5,3,0,4,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step385043 : Forces 13 101 14 [1,6,11,0,9,0,5,3,0,4,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step440421 : Forces 13 101 16 [1,6,11,13,9,0,5,3,0,4,10,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step440422 : Forces 13 101 16 [1,6,11,13,9,15,5,3,0,4,10,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step440423 : Forces 13 101 16 [1,6,11,13,9,0,5,3,15,4,10,2] [] Required := by
  refine collision 0 4 8 12 31 ?_
  decide +kernel

theorem step422615 : Forces 13 101 15 [1,6,11,13,9,0,5,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step440421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440422⟩, True.intro⟩, True.intro⟩, step440423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385044 : Forces 13 101 14 [1,6,11,13,9,0,5,3,0,4,10,2] [] Required := by
  refine advance 9 11 ?_ step422615
  decide +kernel

theorem step385045 : Forces 13 101 14 [1,6,11,0,9,13,5,3,0,4,10,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step385046 : Forces 13 101 14 [1,6,11,0,9,0,5,3,13,4,10,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step314625 : Forces 13 101 13 [1,6,11,0,9,0,5,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step385043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385044⟩, True.intro⟩, step385045⟩, True.intro⟩, True.intro⟩, step385046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221428 : Forces 13 101 12 [1,6,11,0,9,0,5,3,0,4,10,2] [] Required := by
  refine advance 10 12 ?_ step314625
  decide +kernel

theorem step221429 : Forces 13 101 12 [1,6,0,11,9,0,5,3,0,4,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6),(769,p 0x18c6)] ?_
  decide +kernel

theorem step221430 : Forces 13 101 12 [1,6,0,0,9,11,5,3,0,4,10,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step221431 : Forces 13 101 12 [1,6,0,0,9,0,5,3,11,4,10,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143561 : Forces 13 101 11 [1,6,0,0,9,0,5,3,0,4,10,2] [] Required := by
  refine splitGap ?_ step221427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221428⟩, step221429⟩, True.intro⟩, step221430⟩, True.intro⟩, True.intro⟩, step221431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82787 : Forces 13 101 10 [1,6,0,0,9,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143557⟩, step143558⟩, True.intro⟩, step143559⟩, True.intro⟩, True.intro⟩, step143560⟩, True.intro⟩, step143561⟩, True.intro⟩
  decide +kernel

theorem step82788 : Forces 13 101 10 [1,6,0,0,0,9,5,3,0,4,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a8c98940c49c524c45134518828c2),(527,p 0x3262d454a4a04a4e44b24418820c2),(263,p 0x3262d42c91c318818c2),(789,p 0xc5ac59218c6)] ?_
  decide +kernel

theorem step82789 : Forces 13 101 10 [1,6,0,0,0,0,5,3,9,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step82790 : Forces 13 101 10 [1,6,0,0,0,0,5,3,0,4,9,2] [] Required := by
  refine priced 9997 [(357,p 0x19312818939544f2c518828c2),(357,p 0x19312818939344f2c518828c2),(357,p 0x12948f2c91c318818c2),(2500,p 0x1a59218c6)] ?_
  decide +kernel

theorem step39739 : Forces 13 101 9 [1,6,0,0,0,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82785⟩, step82786⟩, step82787⟩, step82788⟩, True.intro⟩, True.intro⟩, step82789⟩, True.intro⟩, step82790⟩, True.intro⟩
  decide +kernel

theorem step17933 : Forces 13 101 8 [1,6,0,0,0,0,5,3,0,4,0,2] [] Required := by
  refine advance 6 8 ?_ step39739
  decide +kernel

theorem step8303 : Forces 13 101 7 [1,6,0,0,0,0,5,3,0,4,0,2] [] Required := by
  refine advance 0 2 ?_ step17933
  decide +kernel

theorem step17934 : Forces 13 101 8 [1,0,6,0,0,0,5,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step17935 : Forces 13 101 8 [1,7,6,0,0,0,5,3,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17936 : Forces 13 101 8 [1,0,6,7,0,0,5,3,0,4,0,2] [] Required := by
  refine priced 10002 [(714,p 0x64c5a8c98940c49c8a241481ca3162882),(715,p 0x64c5a8992941114a5122082)] ?_
  decide +kernel

theorem step17937 : Forces 13 101 8 [1,0,6,0,7,0,5,3,0,4,0,2] [] Required := by
  refine priced 10001 [(94,p 0x64c5a8c98940c49ca9062911c83162882),(378,p 0x64c5a8c98940c49c99062911883162882),(471,p 0x64c5a8a94940a49c890628b1483122082),(189,p 0x64c5a8a94940949c890628b14830e1882),(660,p 0x64c5a8318c10840e1882)] ?_
  decide +kernel

theorem step17938 : Forces 13 101 8 [1,0,6,0,0,7,5,3,0,4,0,2] [] Required := by
  refine priced 10000 [(372,p 0x64c5a8c98940c49c624c4d120831a3082),(27,p 0x64c5a8c98940a49c524c44d1483122082),(399,p 0x64c5a8a94940a49c4a4c44b1083122082),(279,p 0x19316a264a5034b10830e1882),(372,p 0x3262d42c910830e1882),(280,p 0xc98b50b10840e1882)] ?_
  decide +kernel

theorem step17939 : Forces 13 101 8 [1,0,6,0,0,0,5,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step17940 : Forces 13 101 8 [1,0,6,0,0,0,5,3,0,4,7,2] [] Required := by
  refine priced 10003 [(278,p 0x1931281893934511c83162882),(625,p 0x19312814939144d1483122082),(139,p 0x12949134910830e1882),(1736,p 0x34b10840a1082)] ?_
  decide +kernel

theorem step8304 : Forces 13 101 7 [1,0,6,0,0,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17935⟩, True.intro⟩, step17936⟩, step17937⟩, step17938⟩, True.intro⟩, True.intro⟩, step17939⟩, True.intro⟩, step17940⟩, True.intro⟩
  decide +kernel

theorem step8305 : Forces 13 101 7 [1,0,0,6,0,0,5,3,0,4,0,2] [] Required := by
  refine priced 10000 [(714,p 0xc98b51931281893934482906962882),(715,p 0x19316a1294912c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step17941 : Forces 13 101 8 [1,0,0,0,6,0,5,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step17942 : Forces 13 101 8 [1,7,0,0,6,0,5,3,0,4,0,2] [] Required := by
  refine collision 0 2 6 8 8 ?_
  decide +kernel

theorem step17943 : Forces 13 101 8 [1,0,7,0,6,0,5,3,0,4,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8c98940c49c99062911c83162882),(277,p 0x64c5a8a94940949c890628b1483122082),(278,p 0x64c5a8a94940949c890628b14830e1882),(833,p 0x316b0a1082),(556,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step17944 : Forces 13 101 8 [1,0,0,7,6,0,5,3,0,4,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17945 : Forces 13 101 8 [1,0,0,0,6,7,5,3,0,4,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464c4a04a4e25261e5962882),(834,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step17946 : Forces 13 101 8 [1,0,0,0,6,0,5,3,7,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step17947 : Forces 13 101 8 [1,0,0,0,6,0,5,3,0,4,7,2] [] Required := by
  refine priced 10003 [(702,p 0x19312818939324c5227962882),(87,p 0x12948f1cc51638e1882),(88,p 0x12948f18c51638a1082),(263,p 0x18c61638a1082),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step8306 : Forces 13 101 7 [1,0,0,0,6,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step17941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17942⟩, step17943⟩, step17944⟩, True.intro⟩, step17945⟩, True.intro⟩, True.intro⟩, step17946⟩, True.intro⟩, step17947⟩, True.intro⟩
  decide +kernel

theorem step8307 : Forces 13 101 7 [1,0,0,0,0,6,5,3,0,4,0,2] [] Required := by
  refine priced 10003 [(313,p 0xc98b519312818938c4988a289a3082),(312,p 0xc98b519312814938a4988a26922082),(313,p 0x3262d44c94a069648e1882),(312,p 0x3262d44c94a069638e1882),(312,p 0x19316a1238e1882)] ?_
  decide +kernel

theorem step8308 : Forces 13 101 7 [1,0,0,0,0,0,5,3,6,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682689e5962882),(1,p 0x3262d431692279a4922082),(1,p 0x19316a1e69638e1882)] ?_
  decide +kernel

theorem step8309 : Forces 13 101 7 [1,0,0,0,0,0,5,3,0,4,6,2] [] Required := by
  refine collision 6 8 10 12 8 ?_
  decide +kernel

theorem step3177 : Forces 13 101 6 [1,0,0,0,0,0,5,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step8302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8303⟩, step8304⟩, step8305⟩, step8306⟩, step8307⟩, True.intro⟩, True.intro⟩, step8308⟩, True.intro⟩, step8309⟩, True.intro⟩
  decide +kernel

theorem step3178 : Forces 13 101 6 [1,0,0,0,0,0,0,3,5,4,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e5962882),(1,p 0xc98b50c5a49a279a4922082),(1,p 0x64c5a889e69638e1882)] ?_
  decide +kernel

theorem step3179 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,4,5,2] [] Required := by
  refine priced 10000 [(556,p 0x64c4a09a289a6922082),(555,p 0x64c4a09a289a5922082),(556,p 0x89a59238a1082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step3180 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x1964c4a09a689e5962882),(1,p 0x196494a09a279a4922082),(1,p 0x194c94a089e69638e1882)] ?_
  decide +kernel

theorem step3181 : Forces 13 101 6 [1,5,0,0,0,0,0,3,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step17948 : Forces 13 101 8 [1,0,5,0,0,0,0,3,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f1483162882),(1,p 0xcb24a504d13cd1083122082),(1,p 0x3299294113cd14840e1882)] ?_
  decide +kernel

theorem step82791 : Forces 13 101 10 [1,7,5,0,0,0,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x6593128269a278a41852082902),(1,p 0x65925282689e68841842082102),(1,p 0x65325282279a2908)] ?_
  decide +kernel

theorem step82792 : Forces 13 101 10 [1,7,5,9,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step143562 : Forces 13 101 11 [1,7,5,0,9,0,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step143563 : Forces 13 101 11 [1,7,5,10,9,0,0,3,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x194c94a089a318a),(1,p 0x154c94a089a318a)] ?_
  decide +kernel

theorem step221432 : Forces 13 101 12 [1,7,5,0,9,10,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221433 : Forces 13 101 12 [1,7,5,11,9,10,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step440424 : Forces 13 101 16 [1,7,5,0,9,10,11,3,0,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step440425 : Forces 13 101 16 [1,7,5,15,9,10,11,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step447782 : Forces 13 101 17 [1,7,5,0,9,10,11,3,15,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447783 : Forces 13 101 17 [1,7,5,16,9,10,11,3,15,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step447784 : Forces 13 101 17 [1,7,5,0,9,10,11,3,15,16,4,2] [] Required := by
  refine priced 2 [(1,p 0x122106)] ?_
  decide +kernel

theorem step440426 : Forces 13 101 16 [1,7,5,0,9,10,11,3,15,0,4,2] [] Required := by
  refine splitGap ?_ step447782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440427 : Forces 13 101 16 [1,7,5,0,9,10,11,3,0,15,4,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step422616 : Forces 13 101 15 [1,7,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step440424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440426⟩, step440427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385047 : Forces 13 101 14 [1,7,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step422616
  decide +kernel

theorem step314626 : Forces 13 101 13 [1,7,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine advance 0 3 ?_ step385047
  decide +kernel

theorem step221434 : Forces 13 101 12 [1,7,5,0,9,10,11,3,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step314626
  decide +kernel

theorem step440428 : Forces 13 101 16 [1,7,5,0,9,10,0,3,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447785 : Forces 13 101 17 [1,7,5,15,9,10,0,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447786 : Forces 13 101 17 [1,7,5,15,9,10,16,3,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step447787 : Forces 13 101 17 [1,7,5,15,9,10,0,3,11,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step440429 : Forces 13 101 16 [1,7,5,15,9,10,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447786⟩, True.intro⟩, True.intro⟩, step447787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447788 : Forces 13 101 17 [1,7,5,0,9,10,15,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447789 : Forces 13 101 17 [1,7,5,16,9,10,15,3,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step447790 : Forces 13 101 17 [1,7,5,0,9,10,15,3,11,16,4,2] [] Required := by
  refine collision 4 7 7 11 34 ?_
  decide +kernel

theorem step440430 : Forces 13 101 16 [1,7,5,0,9,10,15,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440431 : Forces 13 101 16 [1,7,5,0,9,10,0,3,11,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step422617 : Forces 13 101 15 [1,7,5,0,9,10,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step440428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440429⟩, True.intro⟩, True.intro⟩, step440430⟩, True.intro⟩, True.intro⟩, step440431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385048 : Forces 13 101 14 [1,7,5,0,9,10,0,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422617
  decide +kernel

theorem step314627 : Forces 13 101 13 [1,7,5,0,9,10,0,3,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step385048
  decide +kernel

theorem step221435 : Forces 13 101 12 [1,7,5,0,9,10,0,3,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step314627
  decide +kernel

theorem step221436 : Forces 13 101 12 [1,7,5,0,9,10,0,3,0,11,4,2] [] Required := by
  refine priced 4 [(1,p 0x264a5020e7162106),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step143564 : Forces 13 101 11 [1,7,5,0,9,10,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221433⟩, True.intro⟩, True.intro⟩, step221434⟩, True.intro⟩, step221435⟩, step221436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143565 : Forces 13 101 11 [1,7,5,0,9,0,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143566 : Forces 13 101 11 [1,7,5,0,9,0,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step143567 : Forces 13 101 11 [1,7,5,0,9,0,0,3,0,10,4,2] [] Required := by
  refine priced 10001 [(1667,p 0x2a4a5044d18c5162106),(1666,p 0xa9294113463142108),(3334,p 0x3c63182108)] ?_
  decide +kernel

theorem step82793 : Forces 13 101 10 [1,7,5,0,9,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143563⟩, True.intro⟩, step143564⟩, step143565⟩, True.intro⟩, step143566⟩, step143567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143568 : Forces 13 101 11 [1,7,5,0,0,9,0,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step143569 : Forces 13 101 11 [1,7,5,10,0,9,0,3,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3299294111ce61a2948),(1,p 0x2a992940739c294a)] ?_
  decide +kernel

theorem step221437 : Forces 13 101 12 [1,7,5,0,10,9,0,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step221438 : Forces 13 101 12 [1,7,5,11,10,9,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1964c4a0992730839439c8),(834,p 0x65325282239cc)] ?_
  decide +kernel

theorem step221439 : Forces 13 101 12 [1,7,5,0,10,9,11,3,0,0,4,2] [] Required := by
  refine priced 10000 [(3333,p 0x6532528122106),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step440432 : Forces 13 101 16 [1,7,5,0,10,9,0,3,11,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step447791 : Forces 13 101 17 [1,7,5,15,10,9,0,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step447792 : Forces 13 101 17 [1,7,5,15,10,9,16,3,11,0,4,2] [] Required := by
  refine collision 2 5 6 9 30 ?_
  decide +kernel

theorem step447793 : Forces 13 101 17 [1,7,5,15,10,9,0,3,11,16,4,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step440433 : Forces 13 101 16 [1,7,5,15,10,9,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447792⟩, True.intro⟩, True.intro⟩, step447793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447794 : Forces 13 101 17 [1,7,5,0,10,9,15,3,11,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447795 : Forces 13 101 17 [1,7,5,16,10,9,15,3,11,0,4,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step447796 : Forces 13 101 17 [1,7,5,0,10,9,15,3,11,16,4,2] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step440434 : Forces 13 101 16 [1,7,5,0,10,9,15,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step447794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440435 : Forces 13 101 16 [1,7,5,0,10,9,0,3,11,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step422618 : Forces 13 101 15 [1,7,5,0,10,9,0,3,11,0,4,2] [] Required := by
  refine splitGap ?_ step440432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440433⟩, True.intro⟩, True.intro⟩, step440434⟩, True.intro⟩, True.intro⟩, step440435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385049 : Forces 13 101 14 [1,7,5,0,10,9,0,3,11,0,4,2] [] Required := by
  refine advance 7 9 ?_ step422618
  decide +kernel

theorem step314628 : Forces 13 101 13 [1,7,5,0,10,9,0,3,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step385049
  decide +kernel

theorem step221440 : Forces 13 101 12 [1,7,5,0,10,9,0,3,11,0,4,2] [] Required := by
  refine advance 1 3 ?_ step314628
  decide +kernel

theorem step221441 : Forces 13 101 12 [1,7,5,0,10,9,0,3,0,11,4,2] [] Required := by
  refine priced 2 [(1,p 0x264a5020e7122106)] ?_
  decide +kernel

theorem step143570 : Forces 13 101 11 [1,7,5,0,10,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step221438⟩, True.intro⟩, True.intro⟩, step221439⟩, True.intro⟩, step221440⟩, step221441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143571 : Forces 13 101 11 [1,7,5,0,0,9,10,3,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143572 : Forces 13 101 11 [1,7,5,0,0,9,0,3,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step143573 : Forces 13 101 11 [1,7,5,0,0,9,0,3,0,10,4,2] [] Required := by
  refine priced 9998 [(588,p 0xc98941320e62268c41852082902),(1177,p 0x992940839c6922106),(588,p 0x264a5020e7162108),(1176,p 0x4a5220e7162108)] ?_
  decide +kernel

theorem step82794 : Forces 13 101 10 [1,7,5,0,0,9,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143569⟩, step143570⟩, True.intro⟩, step143571⟩, True.intro⟩, step143572⟩, step143573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82795 : Forces 13 101 10 [1,7,5,0,0,0,9,3,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82796 : Forces 13 101 10 [1,7,5,0,0,0,0,3,9,0,4,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step82797 : Forces 13 101 10 [1,7,5,0,0,0,0,3,0,9,4,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step39740 : Forces 13 101 9 [1,7,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82792⟩, step82793⟩, step82794⟩, step82795⟩, True.intro⟩, step82796⟩, step82797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17949 : Forces 13 101 8 [1,7,5,0,0,0,0,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step39740
  decide +kernel

theorem step39741 : Forces 13 101 9 [1,0,5,7,0,0,0,3,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a2394814a3162882),(1,p 0x32c92941344f18a4122082),(1,p 0x3299294113cd14a40e1882)] ?_
  decide +kernel

theorem step39742 : Forces 13 101 9 [1,8,5,7,0,0,0,3,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step39743 : Forces 13 101 9 [1,0,5,7,8,0,0,3,0,0,4,2] [] Required := by
  refine priced 9999 [(370,p 0x32c9894194c9314418820c31a3082),(371,p 0x32c989413448314318818c3162882),(185,p 0x194c94a089a318a18c4122082),(555,p 0x32992941118c60e1882)] ?_
  decide +kernel

theorem step82798 : Forces 13 101 10 [1,0,5,7,0,8,0,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step82799 : Forces 13 101 10 [1,9,5,7,0,8,0,3,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x65729282641cc3462902946),(1,p 0x65525282641cc3462902946)] ?_
  decide +kernel

theorem step82800 : Forces 13 101 10 [1,0,5,7,9,8,0,3,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step82801 : Forces 13 101 10 [1,0,5,7,0,8,9,3,0,0,4,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step82802 : Forces 13 101 10 [1,0,5,7,0,8,0,3,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step143574 : Forces 13 101 11 [1,0,5,7,0,8,0,3,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143575 : Forces 13 101 11 [1,10,5,7,0,8,0,3,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step143576 : Forces 13 101 11 [1,0,5,7,10,8,0,3,0,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step143577 : Forces 13 101 11 [1,0,5,7,0,8,10,3,0,9,4,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143578 : Forces 13 101 11 [1,0,5,7,0,8,0,3,10,9,4,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82803 : Forces 13 101 10 [1,0,5,7,0,8,0,3,0,9,4,2] [] Required := by
  refine splitGap ?_ step143574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143575⟩, True.intro⟩, True.intro⟩, step143576⟩, True.intro⟩, step143577⟩, True.intro⟩, step143578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39744 : Forces 13 101 9 [1,0,5,7,0,8,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82799⟩, True.intro⟩, True.intro⟩, step82800⟩, True.intro⟩, step82801⟩, True.intro⟩, step82802⟩, step82803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82804 : Forces 13 101 10 [1,0,5,7,0,0,8,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step82805 : Forces 13 101 10 [1,9,5,7,0,0,8,3,0,0,4,2] [] Required := by
  refine priced 10000 [(1111,p 0x32992940949c89a2948),(1111,p 0x5d325281e294a),(1111,p 0x5d325281a294a),(1111,p 0x55325281a294a),(1112,p 0x294a1a294a),(2222,p 0x294a)] ?_
  decide +kernel

theorem step82806 : Forces 13 101 10 [1,0,5,7,9,0,8,3,0,0,4,2] [] Required := by
  refine priced 10005 [(556,p 0x1964c4a0624e4c831441881cc3162882),(333,p 0x65525281293911cc5162882),(111,p 0x65325281293911cc5122082),(556,p 0xca64a501cc60e1882)] ?_
  decide +kernel

theorem step143579 : Forces 13 101 11 [1,0,5,7,0,9,8,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step143580 : Forces 13 101 11 [1,10,5,7,0,9,8,3,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 11 ?_
  decide +kernel

theorem step143581 : Forces 13 101 11 [1,0,5,7,10,9,8,3,0,0,4,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step143582 : Forces 13 101 11 [1,0,5,7,0,9,8,3,10,0,4,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a48c520628e314626414820a3162882),(2333,p 0xa1082)] ?_
  decide +kernel

theorem step143583 : Forces 13 101 11 [1,0,5,7,0,9,8,3,0,10,4,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0624e29262241481ca3162882),(2,p 0x992940d14a40e1882),(1,p 0x264a5014a50e1882)] ?_
  decide +kernel

theorem step82807 : Forces 13 101 10 [1,0,5,7,0,9,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143580⟩, True.intro⟩, True.intro⟩, step143581⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143582⟩, step143583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82808 : Forces 13 101 10 [1,0,5,7,0,0,8,3,9,0,4,2] [] Required := by
  refine collision 2 4 7 9 12 ?_
  decide +kernel

theorem step82809 : Forces 13 101 10 [1,0,5,7,0,0,8,3,0,9,4,2] [] Required := by
  refine priced 10000 [(625,p 0xc98940c49c9a2414818a3162882),(625,p 0x264a5044b14a40e1882),(312,p 0x264a503cb14a40e1882),(626,p 0xd14a50a1082)] ?_
  decide +kernel

theorem step39745 : Forces 13 101 9 [1,0,5,7,0,0,8,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step82804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82805⟩, True.intro⟩, True.intro⟩, step82806⟩, step82807⟩, True.intro⟩, True.intro⟩, step82808⟩, step82809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39746 : Forces 13 101 9 [1,0,5,7,0,0,0,3,8,0,4,2] [] Required := by
  refine priced 20 [(2,p 0x32629231482a9a2314818a3162882),(1,p 0x1118c60e1882)] ?_
  decide +kernel

theorem step39747 : Forces 13 101 9 [1,0,5,7,0,0,0,3,0,8,4,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step17950 : Forces 13 101 8 [1,0,5,7,0,0,0,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step39741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39742⟩, True.intro⟩, True.intro⟩, step39743⟩, step39744⟩, step39745⟩, True.intro⟩, step39746⟩, step39747⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10397 : Forces 13 101 8 [1,2,0,0,0,6,0,4,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10398 : Forces 13 101 8 [1,2,7,0,0,6,0,4,0,0,0,5] [] Required := by
  refine priced 9999 [(519,p 0xcb2c98941524e62268c41862083102),(260,p 0xcb2a94941120e61a58841842082102),(130,p 0xcb2a92941120e61a58841842082102),(260,p 0xcb2a92941120e61a48841842082102),(649,p 0xcae99294111ce61a2108),(130,p 0x32aa64a5020e71a2108),(520,p 0x32a92948739c294a)] ?_
  decide +kernel

theorem step10399 : Forces 13 101 8 [1,2,0,7,0,6,0,4,0,0,0,5] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step22144 : Forces 13 101 9 [1,2,0,0,7,6,0,4,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step22145 : Forces 13 101 9 [1,2,8,0,7,6,0,4,0,0,0,5] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step22146 : Forces 13 101 9 [1,2,0,8,7,6,0,4,0,0,0,5] [] Required := by
  refine priced 9997 [(476,p 0x65964c4a0a94730839441c834618830c2),(119,p 0x32cb25a504c939839ca24418820c2),(357,p 0x32cae52504c939839ca24418820c2),(238,p 0x1965525282241cc24418820c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step22147 : Forces 13 101 9 [1,2,0,0,7,6,8,4,0,0,0,5] [] Required := by
  refine priced 10000 [(833,p 0x32cb26250252712930f2c518828c2),(834,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step22148 : Forces 13 101 9 [1,2,0,0,7,6,0,4,8,0,0,5] [] Required := by
  refine priced 10003 [(256,p 0x659314918a41728e612728f2c518828c2),(513,p 0x659314918a41324e610728f2c518828c2),(257,p 0x659314918a41324e610728d2c518828c2)] ?_
  decide +kernel

theorem step22149 : Forces 13 101 9 [1,2,0,0,7,6,0,4,0,8,0,5] [] Required := by
  refine priced 10003 [(741,p 0x64c5a8c98941528e612728f34618830c2),(370,p 0xc96b5094a488e73091c318818c2)] ?_
  decide +kernel

theorem step22150 : Forces 13 101 9 [1,2,0,0,7,6,0,4,0,0,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step10400 : Forces 13 101 8 [1,2,0,0,7,6,0,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step22144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22145⟩, step22146⟩, True.intro⟩, True.intro⟩, step22147⟩, True.intro⟩, step22148⟩, step22149⟩, step22150⟩, True.intro⟩
  decide +kernel

theorem step10401 : Forces 13 101 8 [1,2,0,0,0,6,7,4,0,0,0,5] [] Required := by
  refine priced 10003 [(351,p 0xcb2c98940c49c5a4c4d134618830c2),(702,p 0x65954a4a04a4e3cd24418820c2),(351,p 0x32ca64a5034b1c318818c2),(175,p 0xcae4a522c91c318818c2)] ?_
  decide +kernel

theorem step10402 : Forces 13 101 8 [1,2,0,0,0,6,0,4,7,0,0,5] [] Required := by
  refine priced 10003 [(385,p 0xcb2629231482e51cc4cf34618830c2),(288,p 0xcb2629231482a51cc44d34618830c2),(96,p 0xcb2629231482a51cc44d24418820c2),(193,p 0xcb25a9229482649cc34b24418820c2),(192,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step22151 : Forces 13 101 9 [1,2,0,0,0,6,0,4,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22152 : Forces 13 101 9 [1,2,8,0,0,6,0,4,0,7,0,5] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c98941524e62268c41862083102),(277,p 0x64c5a8a94941120e61e58841842082102),(278,p 0x64c5a8a94941120e61a48841842082102),(833,p 0x64c5a899294111ce61a2108)] ?_
  decide +kernel

theorem step22153 : Forces 13 101 9 [1,2,0,8,0,6,0,4,0,7,0,5] [] Required := by
  refine priced 10003 [(439,p 0x64c5a8c98941728e622414834618830c2),(87,p 0x64c5a8c96941320e61e314824418820c2),(351,p 0x64c5a8b94941320e61e314824418820c2),(88,p 0x64c5a8b94941120e61e314824418820c2),(175,p 0x64c5a8a94941120e61e314824418820c2),(88,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step49961 : Forces 13 101 10 [1,2,0,0,8,6,0,4,0,7,0,5] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49962 : Forces 13 101 10 [1,2,9,0,8,6,0,4,0,7,0,5] [] Required := by
  refine priced 9999 [(161,p 0x3262d464c4a0a94730939478c41862083102),(484,p 0x3262d464c4a0a92730839478c41862083102),(968,p 0x64b5a8992940839c2108),(645,p 0x192d6a12948839c2108)] ?_
  decide +kernel

theorem step49963 : Forces 13 101 10 [1,2,0,9,8,6,0,4,0,7,0,5] [] Required := by
  refine priced 9998 [(347,p 0x3262d464c4a0a94730839441c834618830c2),(139,p 0x3262d464c4a0a94730839439c824418820c2),(833,p 0x19316a2e525044839839ca24418820c2),(70,p 0x2d6b1e39cc)] ?_
  decide +kernel

theorem step49964 : Forces 13 101 10 [1,2,0,0,8,6,9,4,0,7,0,5] [] Required := by
  refine priced 10006 [(233,p 0x3262d464c4a0624e31261492913c618830c2),(232,p 0x19316a2a5250252712930d24418820c2),(698,p 0xc98b515292812938d24418820c2),(465,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step49965 : Forces 13 101 10 [1,2,0,0,8,6,0,4,9,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step49966 : Forces 13 101 10 [1,2,0,0,8,6,0,4,0,7,9,5] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step22154 : Forces 13 101 9 [1,2,0,0,8,6,0,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step49961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49962⟩, step49963⟩, True.intro⟩, True.intro⟩, step49964⟩, True.intro⟩, step49965⟩, True.intro⟩, step49966⟩, True.intro⟩
  decide +kernel

theorem step22155 : Forces 13 101 9 [1,2,0,0,0,6,8,4,0,7,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22156 : Forces 13 101 9 [1,2,0,0,0,6,0,4,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49967 : Forces 13 101 10 [1,2,0,0,0,6,0,4,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49968 : Forces 13 101 10 [1,2,9,0,0,6,0,4,0,7,8,5] [] Required := by
  refine priced 10002 [(1429,p 0xa94941120e61a58841842082102),(714,p 0xa9294111ce61a2108),(2143,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step100588 : Forces 13 101 11 [1,2,0,9,0,6,0,4,0,7,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100589 : Forces 13 101 11 [1,2,10,9,0,6,0,4,0,7,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100590 : Forces 13 101 11 [1,2,0,9,10,6,0,4,0,7,8,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100591 : Forces 13 101 11 [1,2,0,9,0,6,10,4,0,7,8,5] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step100592 : Forces 13 101 11 [1,2,0,9,0,6,0,4,10,7,8,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49969 : Forces 13 101 10 [1,2,0,9,0,6,0,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step100588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100589⟩, True.intro⟩, step100590⟩, True.intro⟩, step100591⟩, True.intro⟩, step100592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49970 : Forces 13 101 10 [1,2,0,0,9,6,0,4,0,7,8,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step49971 : Forces 13 101 10 [1,2,0,0,0,6,9,4,0,7,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49972 : Forces 13 101 10 [1,2,0,0,0,6,0,4,9,7,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22157 : Forces 13 101 9 [1,2,0,0,0,6,0,4,0,7,8,5] [] Required := by
  refine splitGap ?_ step49967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49968⟩, step49969⟩, step49970⟩, True.intro⟩, step49971⟩, True.intro⟩, step49972⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10403 : Forces 13 101 8 [1,2,0,0,0,6,0,4,0,7,0,5] [] Required := by
  refine splitGap ?_ step22151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22152⟩, step22153⟩, step22154⟩, True.intro⟩, step22155⟩, True.intro⟩, step22156⟩, True.intro⟩, step22157⟩, True.intro⟩
  decide +kernel

theorem step22158 : Forces 13 101 9 [1,2,0,0,0,6,0,4,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22159 : Forces 13 101 9 [1,2,8,0,0,6,0,4,0,0,7,5] [] Required := by
  refine priced 9999 [(526,p 0x32c98941524e62268c41862083102),(351,p 0x32b94941120e61a58841842082102),(176,p 0x32992941120e61a58841842082102),(1052,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step49973 : Forces 13 101 10 [1,2,0,8,0,6,0,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49974 : Forces 13 101 10 [1,2,9,8,0,6,0,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49975 : Forces 13 101 10 [1,2,0,8,9,6,0,4,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step100593 : Forces 13 101 11 [1,2,0,8,0,6,9,4,0,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step100594 : Forces 13 101 11 [1,2,10,8,0,6,9,4,0,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100595 : Forces 13 101 11 [1,2,0,8,10,6,9,4,0,0,7,5] [] Required := by
  refine priced 28 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x1964b4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step100596 : Forces 13 101 11 [1,2,0,8,0,6,9,4,10,0,7,5] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step165831 : Forces 13 101 12 [1,2,0,8,0,6,9,4,0,10,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step165832 : Forces 13 101 12 [1,2,11,8,0,6,9,4,0,10,7,5] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step165833 : Forces 13 101 12 [1,2,0,8,11,6,9,4,0,10,7,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step165834 : Forces 13 101 12 [1,2,0,8,0,6,9,4,11,10,7,5] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step100597 : Forces 13 101 11 [1,2,0,8,0,6,9,4,0,10,7,5] [] Required := by
  refine splitGap ?_ step165831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165832⟩, True.intro⟩, step165833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49976 : Forces 13 101 10 [1,2,0,8,0,6,9,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step100593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100594⟩, True.intro⟩, step100595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100596⟩, step100597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49977 : Forces 13 101 10 [1,2,0,8,0,6,0,4,9,0,7,5] [] Required := by
  refine priced 102 [(1,p 0x19314918a41528e626414834618830c2),(4,p 0x19314918a41524e622394834618830c2),(2,p 0x19314916a41324e61e314824418820c2),(5,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step100598 : Forces 13 101 11 [1,2,0,8,0,6,0,4,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100599 : Forces 13 101 11 [1,2,10,8,0,6,0,4,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100600 : Forces 13 101 11 [1,2,0,8,10,6,0,4,0,9,7,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step100601 : Forces 13 101 11 [1,2,0,8,0,6,10,4,0,9,7,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step100602 : Forces 13 101 11 [1,2,0,8,0,6,0,4,10,9,7,5] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step49978 : Forces 13 101 10 [1,2,0,8,0,6,0,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step100598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100599⟩, True.intro⟩, step100600⟩, True.intro⟩, step100601⟩, True.intro⟩, step100602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22160 : Forces 13 101 9 [1,2,0,8,0,6,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step49973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49974⟩, True.intro⟩, step49975⟩, True.intro⟩, step49976⟩, True.intro⟩, step49977⟩, step49978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49979 : Forces 13 101 10 [1,2,0,0,8,6,0,4,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49980 : Forces 13 101 10 [1,2,9,0,8,6,0,4,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49981 : Forces 13 101 10 [1,2,0,9,8,6,0,4,0,0,7,5] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49982 : Forces 13 101 10 [1,2,0,0,8,6,9,4,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49983 : Forces 13 101 10 [1,2,0,0,8,6,0,4,9,0,7,5] [] Required := by
  refine priced 10002 [(556,p 0x19314918a41524e612728d34618830c2),(555,p 0x19314916a41324e610728d24418820c2)] ?_
  decide +kernel

theorem step100603 : Forces 13 101 11 [1,2,0,0,8,6,0,4,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step100604 : Forces 13 101 11 [1,2,10,0,8,6,0,4,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100605 : Forces 13 101 11 [1,2,0,10,8,6,0,4,0,9,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100606 : Forces 13 101 11 [1,2,0,0,8,6,10,4,0,9,7,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step100607 : Forces 13 101 11 [1,2,0,0,8,6,0,4,10,9,7,5] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step49984 : Forces 13 101 10 [1,2,0,0,8,6,0,4,0,9,7,5] [] Required := by
  refine splitGap ?_ step100603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100604⟩, step100605⟩, True.intro⟩, True.intro⟩, step100606⟩, True.intro⟩, step100607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22161 : Forces 13 101 9 [1,2,0,0,8,6,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step49979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49980⟩, step49981⟩, True.intro⟩, True.intro⟩, step49982⟩, True.intro⟩, step49983⟩, step49984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22162 : Forces 13 101 9 [1,2,0,0,0,6,8,4,0,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step22163 : Forces 13 101 9 [1,2,0,0,0,6,0,4,8,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step49985 : Forces 13 101 10 [1,2,0,0,0,6,0,4,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49986 : Forces 13 101 10 [1,2,9,0,0,6,0,4,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100608 : Forces 13 101 11 [1,2,0,9,0,6,0,4,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step100609 : Forces 13 101 11 [1,2,10,9,0,6,0,4,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100610 : Forces 13 101 11 [1,2,0,9,10,6,0,4,0,8,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step100611 : Forces 13 101 11 [1,2,0,9,0,6,10,4,0,8,7,5] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step100612 : Forces 13 101 11 [1,2,0,9,0,6,0,4,10,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step49987 : Forces 13 101 10 [1,2,0,9,0,6,0,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step100608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100609⟩, True.intro⟩, step100610⟩, True.intro⟩, step100611⟩, True.intro⟩, step100612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49988 : Forces 13 101 10 [1,2,0,0,9,6,0,4,0,8,7,5] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step49989 : Forces 13 101 10 [1,2,0,0,0,6,9,4,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step49990 : Forces 13 101 10 [1,2,0,0,0,6,0,4,9,8,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22164 : Forces 13 101 9 [1,2,0,0,0,6,0,4,0,8,7,5] [] Required := by
  refine splitGap ?_ step49985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49986⟩, step49987⟩, step49988⟩, True.intro⟩, step49989⟩, True.intro⟩, step49990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10404 : Forces 13 101 8 [1,2,0,0,0,6,0,4,0,0,7,5] [] Required := by
  refine splitGap ?_ step22158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22159⟩, step22160⟩, step22161⟩, True.intro⟩, step22162⟩, True.intro⟩, step22163⟩, step22164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4162 : Forces 13 101 7 [1,2,0,0,0,6,0,4,0,0,0,5] [] Required := by
  refine splitGap ?_ step10397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10398⟩, step10399⟩, step10400⟩, True.intro⟩, step10401⟩, True.intro⟩, step10402⟩, step10403⟩, step10404⟩, True.intro⟩
  decide +kernel

end Pure13L101

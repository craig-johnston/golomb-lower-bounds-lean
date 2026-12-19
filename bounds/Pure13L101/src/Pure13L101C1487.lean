import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40908 : Forces 13 101 9 [1,4,0,0,0,7,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85064 : Forces 13 101 10 [1,4,8,0,0,7,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step85065 : Forces 13 101 10 [1,4,8,9,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146311 : Forces 13 101 11 [1,4,8,0,9,7,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146312 : Forces 13 101 11 [1,4,8,10,9,7,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146313 : Forces 13 101 11 [1,4,8,0,9,7,10,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146314 : Forces 13 101 11 [1,4,8,0,9,7,0,6,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146315 : Forces 13 101 11 [1,4,8,0,9,7,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step85066 : Forces 13 101 10 [1,4,8,0,9,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146312⟩, True.intro⟩, True.intro⟩, step146313⟩, True.intro⟩, step146314⟩, True.intro⟩, step146315⟩, True.intro⟩
  decide +kernel

theorem step85067 : Forces 13 101 10 [1,4,8,0,0,7,9,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85068 : Forces 13 101 10 [1,4,8,0,0,7,0,6,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step85069 : Forces 13 101 10 [1,4,8,0,0,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40909 : Forces 13 101 9 [1,4,8,0,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85065⟩, step85066⟩, True.intro⟩, step85067⟩, True.intro⟩, step85068⟩, True.intro⟩, step85069⟩, True.intro⟩
  decide +kernel

theorem step85070 : Forces 13 101 10 [1,4,0,8,0,7,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85071 : Forces 13 101 10 [1,4,9,8,0,7,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146316 : Forces 13 101 11 [1,4,0,8,9,7,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146317 : Forces 13 101 11 [1,4,10,8,9,7,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step146318 : Forces 13 101 11 [1,4,0,8,9,7,10,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146319 : Forces 13 101 11 [1,4,0,8,9,7,0,6,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step224884 : Forces 13 101 12 [1,4,0,8,9,7,0,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step224885 : Forces 13 101 12 [1,4,11,8,9,7,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224886 : Forces 13 101 12 [1,4,0,8,9,7,11,6,0,3,10,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step224887 : Forces 13 101 12 [1,4,0,8,9,7,0,6,11,3,10,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step146320 : Forces 13 101 11 [1,4,0,8,9,7,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224886⟩, True.intro⟩, step224887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85072 : Forces 13 101 10 [1,4,0,8,9,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146318⟩, True.intro⟩, step146319⟩, True.intro⟩, step146320⟩, True.intro⟩
  decide +kernel

theorem step146321 : Forces 13 101 11 [1,4,0,8,0,7,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146322 : Forces 13 101 11 [1,4,10,8,0,7,9,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224888 : Forces 13 101 12 [1,4,0,8,10,7,9,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224889 : Forces 13 101 12 [1,4,11,8,10,7,9,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224890 : Forces 13 101 12 [1,4,0,8,10,7,9,6,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224891 : Forces 13 101 12 [1,4,0,8,10,7,9,6,0,3,11,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step146323 : Forces 13 101 11 [1,4,0,8,10,7,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224890⟩, True.intro⟩, step224891⟩, True.intro⟩
  decide +kernel

theorem step146324 : Forces 13 101 11 [1,4,0,8,0,7,9,6,10,3,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step146325 : Forces 13 101 11 [1,4,0,8,0,7,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85073 : Forces 13 101 10 [1,4,0,8,0,7,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146322⟩, True.intro⟩, step146323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146324⟩, True.intro⟩, step146325⟩, True.intro⟩
  decide +kernel

theorem step85074 : Forces 13 101 10 [1,4,0,8,0,7,0,6,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146326 : Forces 13 101 11 [1,4,0,8,0,7,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146327 : Forces 13 101 11 [1,4,10,8,0,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387247 : Forces 13 101 14 [1,4,0,8,10,7,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387248 : Forces 13 101 14 [1,4,13,8,10,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step441113 : Forces 13 101 16 [1,4,0,8,10,7,13,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441114 : Forces 13 101 16 [1,4,15,8,10,7,13,6,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441115 : Forces 13 101 16 [1,4,0,8,10,7,13,6,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step423985 : Forces 13 101 15 [1,4,0,8,10,7,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387249 : Forces 13 101 14 [1,4,0,8,10,7,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423985
  decide +kernel

theorem step387250 : Forces 13 101 14 [1,4,0,8,10,7,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318194 : Forces 13 101 13 [1,4,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387248⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387249⟩, True.intro⟩, step387250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224892 : Forces 13 101 12 [1,4,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318194
  decide +kernel

theorem step146328 : Forces 13 101 11 [1,4,0,8,10,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224892
  decide +kernel

theorem step387251 : Forces 13 101 14 [1,4,0,8,0,7,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387252 : Forces 13 101 14 [1,4,13,8,0,7,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step441116 : Forces 13 101 16 [1,4,0,8,13,7,10,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441117 : Forces 13 101 16 [1,4,15,8,13,7,10,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step441118 : Forces 13 101 16 [1,4,0,8,13,7,10,6,15,3,9,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step423986 : Forces 13 101 15 [1,4,0,8,13,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441117⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387253 : Forces 13 101 14 [1,4,0,8,13,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423986
  decide +kernel

theorem step387254 : Forces 13 101 14 [1,4,0,8,0,7,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318195 : Forces 13 101 13 [1,4,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387252⟩, True.intro⟩, step387253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224893 : Forces 13 101 12 [1,4,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318195
  decide +kernel

theorem step146329 : Forces 13 101 11 [1,4,0,8,0,7,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224893
  decide +kernel

theorem step146330 : Forces 13 101 11 [1,4,0,8,0,7,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85075 : Forces 13 101 10 [1,4,0,8,0,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146327⟩, True.intro⟩, step146328⟩, True.intro⟩, step146329⟩, True.intro⟩, step146330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40910 : Forces 13 101 9 [1,4,0,8,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85071⟩, True.intro⟩, step85072⟩, True.intro⟩, step85073⟩, True.intro⟩, step85074⟩, True.intro⟩, step85075⟩, True.intro⟩
  decide +kernel

theorem step85076 : Forces 13 101 10 [1,4,0,0,8,7,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146331 : Forces 13 101 11 [1,4,9,0,8,7,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146332 : Forces 13 101 11 [1,4,9,10,8,7,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step224894 : Forces 13 101 12 [1,4,9,0,8,7,10,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224895 : Forces 13 101 12 [1,4,9,11,8,7,10,6,0,3,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step224896 : Forces 13 101 12 [1,4,9,0,8,7,10,6,11,3,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step224897 : Forces 13 101 12 [1,4,9,0,8,7,10,6,0,3,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step146333 : Forces 13 101 11 [1,4,9,0,8,7,10,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224896⟩, True.intro⟩, step224897⟩, True.intro⟩
  decide +kernel

theorem step146334 : Forces 13 101 11 [1,4,9,0,8,7,0,6,10,3,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step146335 : Forces 13 101 11 [1,4,9,0,8,7,0,6,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85077 : Forces 13 101 10 [1,4,9,0,8,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146332⟩, True.intro⟩, True.intro⟩, step146333⟩, True.intro⟩, step146334⟩, True.intro⟩, step146335⟩, True.intro⟩
  decide +kernel

theorem step146336 : Forces 13 101 11 [1,4,0,9,8,7,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146337 : Forces 13 101 11 [1,4,10,9,8,7,0,6,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146338 : Forces 13 101 11 [1,4,0,9,8,7,10,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146339 : Forces 13 101 11 [1,4,0,9,8,7,0,6,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step146340 : Forces 13 101 11 [1,4,0,9,8,7,0,6,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step85078 : Forces 13 101 10 [1,4,0,9,8,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146338⟩, True.intro⟩, step146339⟩, True.intro⟩, step146340⟩, True.intro⟩
  decide +kernel

theorem step85079 : Forces 13 101 10 [1,4,0,0,8,7,9,6,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step85080 : Forces 13 101 10 [1,4,0,0,8,7,0,6,9,3,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step146341 : Forces 13 101 11 [1,4,0,0,8,7,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step146342 : Forces 13 101 11 [1,4,10,0,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387255 : Forces 13 101 14 [1,4,0,10,8,7,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387256 : Forces 13 101 14 [1,4,13,10,8,7,0,6,0,3,9,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step448175 : Forces 13 101 17 [1,4,0,10,8,7,13,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448176 : Forces 13 101 17 [1,4,16,10,8,7,13,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step448177 : Forces 13 101 17 [1,4,0,10,8,7,13,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step441119 : Forces 13 101 16 [1,4,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423987 : Forces 13 101 15 [1,4,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441119
  decide +kernel

theorem step387257 : Forces 13 101 14 [1,4,0,10,8,7,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423987
  decide +kernel

theorem step387258 : Forces 13 101 14 [1,4,0,10,8,7,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318196 : Forces 13 101 13 [1,4,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387257⟩, True.intro⟩, step387258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224898 : Forces 13 101 12 [1,4,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318196
  decide +kernel

theorem step146343 : Forces 13 101 11 [1,4,0,10,8,7,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224898
  decide +kernel

theorem step387259 : Forces 13 101 14 [1,4,0,0,8,7,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step387260 : Forces 13 101 14 [1,4,13,0,8,7,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step450790 : Forces 13 101 19 [1,4,0,13,8,7,10,6,0,3,9,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450791 : Forces 13 101 19 [1,4,18,13,8,7,10,6,0,3,9,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step450792 : Forces 13 101 19 [1,4,0,13,8,7,10,6,18,3,9,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step450248 : Forces 13 101 18 [1,4,0,13,8,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step450790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448178 : Forces 13 101 17 [1,4,0,13,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step450248
  decide +kernel

theorem step441120 : Forces 13 101 16 [1,4,0,13,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448178
  decide +kernel

theorem step423988 : Forces 13 101 15 [1,4,0,13,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 4 6 ?_ step441120
  decide +kernel

theorem step387261 : Forces 13 101 14 [1,4,0,13,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423988
  decide +kernel

theorem step387262 : Forces 13 101 14 [1,4,0,0,8,7,10,6,13,3,9,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step318197 : Forces 13 101 13 [1,4,0,0,8,7,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387260⟩, step387261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224899 : Forces 13 101 12 [1,4,0,0,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318197
  decide +kernel

theorem step146344 : Forces 13 101 11 [1,4,0,0,8,7,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224899
  decide +kernel

theorem step146345 : Forces 13 101 11 [1,4,0,0,8,7,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step85081 : Forces 13 101 10 [1,4,0,0,8,7,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146342⟩, step146343⟩, True.intro⟩, True.intro⟩, step146344⟩, True.intro⟩, step146345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40911 : Forces 13 101 9 [1,4,0,0,8,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85077⟩, step85078⟩, True.intro⟩, True.intro⟩, step85079⟩, True.intro⟩, step85080⟩, True.intro⟩, step85081⟩, True.intro⟩
  decide +kernel

theorem step85082 : Forces 13 101 10 [1,4,0,0,0,7,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85083 : Forces 13 101 10 [1,4,9,0,0,7,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146346 : Forces 13 101 11 [1,4,0,9,0,7,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146347 : Forces 13 101 11 [1,4,10,9,0,7,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224900 : Forces 13 101 12 [1,4,0,9,10,7,8,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224901 : Forces 13 101 12 [1,4,11,9,10,7,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224902 : Forces 13 101 12 [1,4,0,9,10,7,8,6,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224903 : Forces 13 101 12 [1,4,0,9,10,7,8,6,0,3,11,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step146348 : Forces 13 101 11 [1,4,0,9,10,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224902⟩, True.intro⟩, step224903⟩, True.intro⟩
  decide +kernel

theorem step146349 : Forces 13 101 11 [1,4,0,9,0,7,8,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146350 : Forces 13 101 11 [1,4,0,9,0,7,8,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85084 : Forces 13 101 10 [1,4,0,9,0,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146347⟩, True.intro⟩, step146348⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146349⟩, True.intro⟩, step146350⟩, True.intro⟩
  decide +kernel

theorem step146351 : Forces 13 101 11 [1,4,0,0,9,7,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146352 : Forces 13 101 11 [1,4,10,0,9,7,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224904 : Forces 13 101 12 [1,4,0,10,9,7,8,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224905 : Forces 13 101 12 [1,4,11,10,9,7,8,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step224906 : Forces 13 101 12 [1,4,0,10,9,7,8,6,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224907 : Forces 13 101 12 [1,4,0,10,9,7,8,6,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step146353 : Forces 13 101 11 [1,4,0,10,9,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224906⟩, True.intro⟩, step224907⟩, True.intro⟩
  decide +kernel

theorem step146354 : Forces 13 101 11 [1,4,0,0,9,7,8,6,10,3,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step146355 : Forces 13 101 11 [1,4,0,0,9,7,8,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85085 : Forces 13 101 10 [1,4,0,0,9,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146352⟩, step146353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146354⟩, True.intro⟩, step146355⟩, True.intro⟩
  decide +kernel

theorem step85086 : Forces 13 101 10 [1,4,0,0,0,7,8,6,9,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step85087 : Forces 13 101 10 [1,4,0,0,0,7,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40912 : Forces 13 101 9 [1,4,0,0,0,7,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85083⟩, step85084⟩, step85085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85086⟩, True.intro⟩, step85087⟩, True.intro⟩
  decide +kernel

theorem step40913 : Forces 13 101 9 [1,4,0,0,0,7,0,6,8,3,0,2] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d231682a51cc44f34518828c2),(681,p 0x64c5a862d231682a41cc3cd2c418820c2),(228,p 0x64c5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step85088 : Forces 13 101 10 [1,4,0,0,0,7,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step85089 : Forces 13 101 10 [1,4,9,0,0,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318198 : Forces 13 101 13 [1,4,0,9,0,7,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318199 : Forces 13 101 13 [1,4,12,9,0,7,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step423989 : Forces 13 101 15 [1,4,0,9,12,7,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423990 : Forces 13 101 15 [1,4,14,9,12,7,0,6,0,3,8,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step423991 : Forces 13 101 15 [1,4,0,9,12,7,14,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423992 : Forces 13 101 15 [1,4,0,9,12,7,0,6,14,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x44839839ca24418820c2),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step387263 : Forces 13 101 14 [1,4,0,9,12,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423990⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423991⟩, True.intro⟩, step423992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318200 : Forces 13 101 13 [1,4,0,9,12,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387263
  decide +kernel

theorem step423993 : Forces 13 101 15 [1,4,0,9,0,7,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423994 : Forces 13 101 15 [1,4,14,9,0,7,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441121 : Forces 13 101 16 [1,4,0,9,14,7,12,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441122 : Forces 13 101 16 [1,4,15,9,14,7,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441123 : Forces 13 101 16 [1,4,0,9,14,7,12,6,15,3,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423995 : Forces 13 101 15 [1,4,0,9,14,7,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423996 : Forces 13 101 15 [1,4,0,9,0,7,12,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387264 : Forces 13 101 14 [1,4,0,9,0,7,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423994⟩, True.intro⟩, step423995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318201 : Forces 13 101 13 [1,4,0,9,0,7,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387264
  decide +kernel

theorem step318202 : Forces 13 101 13 [1,4,0,9,0,7,0,6,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224908 : Forces 13 101 12 [1,4,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318199⟩, True.intro⟩, step318200⟩, True.intro⟩, step318201⟩, True.intro⟩, step318202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146356 : Forces 13 101 11 [1,4,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224908
  decide +kernel

theorem step85090 : Forces 13 101 10 [1,4,0,9,0,7,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146356
  decide +kernel

theorem step318203 : Forces 13 101 13 [1,4,0,0,9,7,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step318204 : Forces 13 101 13 [1,4,12,0,9,7,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step423997 : Forces 13 101 15 [1,4,0,12,9,7,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step441124 : Forces 13 101 16 [1,4,14,12,9,7,0,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step441125 : Forces 13 101 16 [1,4,14,12,9,7,15,6,0,3,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step441126 : Forces 13 101 16 [1,4,14,12,9,7,0,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423998 : Forces 13 101 15 [1,4,14,12,9,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441125⟩, True.intro⟩, step441126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423999 : Forces 13 101 15 [1,4,0,12,9,7,14,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step441127 : Forces 13 101 16 [1,4,0,12,9,7,0,6,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441128 : Forces 13 101 16 [1,4,15,12,9,7,0,6,14,3,8,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step441129 : Forces 13 101 16 [1,4,0,12,9,7,15,6,14,3,8,2] [] Required := by
  refine collision 4 7 7 11 31 ?_
  decide +kernel

theorem step424000 : Forces 13 101 15 [1,4,0,12,9,7,0,6,14,3,8,2] [] Required := by
  refine splitGap ?_ step441127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387265 : Forces 13 101 14 [1,4,0,12,9,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423999⟩, True.intro⟩, step424000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318205 : Forces 13 101 13 [1,4,0,12,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387265
  decide +kernel

theorem step424001 : Forces 13 101 15 [1,4,0,0,9,7,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step424002 : Forces 13 101 15 [1,4,14,0,9,7,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441130 : Forces 13 101 16 [1,4,0,14,9,7,12,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441131 : Forces 13 101 16 [1,4,15,14,9,7,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step441132 : Forces 13 101 16 [1,4,0,14,9,7,12,6,15,3,8,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step424003 : Forces 13 101 15 [1,4,0,14,9,7,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441131⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424004 : Forces 13 101 15 [1,4,0,0,9,7,12,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step387266 : Forces 13 101 14 [1,4,0,0,9,7,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step424001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step424002⟩, step424003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step424004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318206 : Forces 13 101 13 [1,4,0,0,9,7,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387266
  decide +kernel

theorem step318207 : Forces 13 101 13 [1,4,0,0,9,7,0,6,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e610728f2c518820c2),(588,p 0x1120e60e728d24418820c2),(589,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step224909 : Forces 13 101 12 [1,4,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318204⟩, step318205⟩, True.intro⟩, True.intro⟩, step318206⟩, True.intro⟩, step318207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146357 : Forces 13 101 11 [1,4,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224909
  decide +kernel

theorem step85091 : Forces 13 101 10 [1,4,0,0,9,7,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146357
  decide +kernel

theorem step85092 : Forces 13 101 10 [1,4,0,0,0,7,9,6,0,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step85093 : Forces 13 101 10 [1,4,0,0,0,7,0,6,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step40914 : Forces 13 101 9 [1,4,0,0,0,7,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step85088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85089⟩, step85090⟩, step85091⟩, True.intro⟩, step85092⟩, True.intro⟩, step85093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18406 : Forces 13 101 8 [1,4,0,0,0,7,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40909⟩, step40910⟩, step40911⟩, True.intro⟩, step40912⟩, True.intro⟩, step40913⟩, True.intro⟩, step40914⟩, True.intro⟩
  decide +kernel

theorem step40915 : Forces 13 101 9 [1,4,0,0,0,0,7,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step40916 : Forces 13 101 9 [1,4,8,0,0,0,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step85094 : Forces 13 101 10 [1,4,0,8,0,0,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85095 : Forces 13 101 10 [1,4,9,8,0,0,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146358 : Forces 13 101 11 [1,4,0,8,9,0,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146359 : Forces 13 101 11 [1,4,10,8,9,0,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step146360 : Forces 13 101 11 [1,4,0,8,9,10,7,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146361 : Forces 13 101 11 [1,4,0,8,9,0,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146362 : Forces 13 101 11 [1,4,0,8,9,0,7,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85096 : Forces 13 101 10 [1,4,0,8,9,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146359⟩, True.intro⟩, True.intro⟩, step146360⟩, True.intro⟩, True.intro⟩, step146361⟩, True.intro⟩, step146362⟩, True.intro⟩
  decide +kernel

theorem step146363 : Forces 13 101 11 [1,4,0,8,0,9,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146364 : Forces 13 101 11 [1,4,10,8,0,9,7,6,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step224910 : Forces 13 101 12 [1,4,0,8,10,9,7,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224911 : Forces 13 101 12 [1,4,11,8,10,9,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224912 : Forces 13 101 12 [1,4,0,8,10,9,7,6,11,3,0,2] [] Required := by
  refine collision 3 6 6 10 27 ?_
  decide +kernel

theorem step224913 : Forces 13 101 12 [1,4,0,8,10,9,7,6,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146365 : Forces 13 101 11 [1,4,0,8,10,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224912⟩, True.intro⟩, step224913⟩, True.intro⟩
  decide +kernel

theorem step146366 : Forces 13 101 11 [1,4,0,8,0,9,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146367 : Forces 13 101 11 [1,4,0,8,0,9,7,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85097 : Forces 13 101 10 [1,4,0,8,0,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146364⟩, True.intro⟩, step146365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146366⟩, True.intro⟩, step146367⟩, True.intro⟩
  decide +kernel

theorem step85098 : Forces 13 101 10 [1,4,0,8,0,0,7,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step146368 : Forces 13 101 11 [1,4,0,8,0,0,7,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step146369 : Forces 13 101 11 [1,4,10,8,0,0,7,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step441133 : Forces 13 101 16 [1,4,0,8,10,0,7,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448179 : Forces 13 101 17 [1,4,15,8,10,0,7,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448180 : Forces 13 101 17 [1,4,15,8,10,16,7,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step448181 : Forces 13 101 17 [1,4,15,8,10,0,7,6,16,3,9,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step441134 : Forces 13 101 16 [1,4,15,8,10,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448180⟩, True.intro⟩, True.intro⟩, step448181⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448182 : Forces 13 101 17 [1,4,0,8,10,15,7,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448183 : Forces 13 101 17 [1,4,16,8,10,15,7,6,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step448184 : Forces 13 101 17 [1,4,0,8,10,15,7,6,16,3,9,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step441135 : Forces 13 101 16 [1,4,0,8,10,15,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448183⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441136 : Forces 13 101 16 [1,4,0,8,10,0,7,6,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step424005 : Forces 13 101 15 [1,4,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441134⟩, True.intro⟩, True.intro⟩, step441135⟩, True.intro⟩, True.intro⟩, step441136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387267 : Forces 13 101 14 [1,4,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424005
  decide +kernel

theorem step318208 : Forces 13 101 13 [1,4,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387267
  decide +kernel

theorem step224914 : Forces 13 101 12 [1,4,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318208
  decide +kernel

theorem step146370 : Forces 13 101 11 [1,4,0,8,10,0,7,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224914
  decide +kernel

theorem step441137 : Forces 13 101 16 [1,4,0,8,0,10,7,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441138 : Forces 13 101 16 [1,4,15,8,0,10,7,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step441139 : Forces 13 101 16 [1,4,0,8,15,10,7,6,0,3,9,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step441140 : Forces 13 101 16 [1,4,0,8,0,10,7,6,15,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step424006 : Forces 13 101 15 [1,4,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441138⟩, True.intro⟩, step441139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387268 : Forces 13 101 14 [1,4,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424006
  decide +kernel

theorem step318209 : Forces 13 101 13 [1,4,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387268
  decide +kernel

theorem step224915 : Forces 13 101 12 [1,4,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318209
  decide +kernel

theorem step146371 : Forces 13 101 11 [1,4,0,8,0,10,7,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224915
  decide +kernel

theorem step146372 : Forces 13 101 11 [1,4,0,8,0,0,7,6,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85099 : Forces 13 101 10 [1,4,0,8,0,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146369⟩, True.intro⟩, step146370⟩, step146371⟩, True.intro⟩, True.intro⟩, step146372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40917 : Forces 13 101 9 [1,4,0,8,0,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85095⟩, True.intro⟩, step85096⟩, step85097⟩, True.intro⟩, True.intro⟩, step85098⟩, True.intro⟩, step85099⟩, True.intro⟩
  decide +kernel

theorem step85100 : Forces 13 101 10 [1,4,0,0,8,0,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step85101 : Forces 13 101 10 [1,4,9,0,8,0,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146373 : Forces 13 101 11 [1,4,0,9,8,0,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146374 : Forces 13 101 11 [1,4,10,9,8,0,7,6,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step146375 : Forces 13 101 11 [1,4,0,9,8,10,7,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146376 : Forces 13 101 11 [1,4,0,9,8,0,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146377 : Forces 13 101 11 [1,4,0,9,8,0,7,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85102 : Forces 13 101 10 [1,4,0,9,8,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146374⟩, True.intro⟩, True.intro⟩, step146375⟩, True.intro⟩, True.intro⟩, step146376⟩, True.intro⟩, step146377⟩, True.intro⟩
  decide +kernel

theorem step146378 : Forces 13 101 11 [1,4,0,0,8,9,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step224916 : Forces 13 101 12 [1,4,10,0,8,9,7,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224917 : Forces 13 101 12 [1,4,10,11,8,9,7,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step224918 : Forces 13 101 12 [1,4,10,0,8,9,7,6,11,3,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step224919 : Forces 13 101 12 [1,4,10,0,8,9,7,6,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146379 : Forces 13 101 11 [1,4,10,0,8,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224918⟩, True.intro⟩, step224919⟩, True.intro⟩
  decide +kernel

theorem step224920 : Forces 13 101 12 [1,4,0,10,8,9,7,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224921 : Forces 13 101 12 [1,4,11,10,8,9,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step224922 : Forces 13 101 12 [1,4,0,10,8,9,7,6,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224923 : Forces 13 101 12 [1,4,0,10,8,9,7,6,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146380 : Forces 13 101 11 [1,4,0,10,8,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224922⟩, True.intro⟩, step224923⟩, True.intro⟩
  decide +kernel

theorem step146381 : Forces 13 101 11 [1,4,0,0,8,9,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146382 : Forces 13 101 11 [1,4,0,0,8,9,7,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step85103 : Forces 13 101 10 [1,4,0,0,8,9,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146379⟩, step146380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146381⟩, True.intro⟩, step146382⟩, True.intro⟩
  decide +kernel

theorem step85104 : Forces 13 101 10 [1,4,0,0,8,0,7,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step146383 : Forces 13 101 11 [1,4,0,0,8,0,7,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step146384 : Forces 13 101 11 [1,4,10,0,8,0,7,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step441141 : Forces 13 101 16 [1,4,0,10,8,0,7,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step448185 : Forces 13 101 17 [1,4,15,10,8,0,7,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448186 : Forces 13 101 17 [1,4,15,10,8,16,7,6,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step448187 : Forces 13 101 17 [1,4,15,10,8,0,7,6,16,3,9,2] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step441142 : Forces 13 101 16 [1,4,15,10,8,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448186⟩, True.intro⟩, True.intro⟩, step448187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448188 : Forces 13 101 17 [1,4,0,10,8,15,7,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448189 : Forces 13 101 17 [1,4,16,10,8,15,7,6,0,3,9,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step448190 : Forces 13 101 17 [1,4,0,10,8,15,7,6,16,3,9,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step441143 : Forces 13 101 16 [1,4,0,10,8,15,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441144 : Forces 13 101 16 [1,4,0,10,8,0,7,6,15,3,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step424007 : Forces 13 101 15 [1,4,0,10,8,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441142⟩, True.intro⟩, True.intro⟩, step441143⟩, True.intro⟩, True.intro⟩, step441144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387269 : Forces 13 101 14 [1,4,0,10,8,0,7,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step424007
  decide +kernel

theorem step318210 : Forces 13 101 13 [1,4,0,10,8,0,7,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step387269
  decide +kernel

theorem step224924 : Forces 13 101 12 [1,4,0,10,8,0,7,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318210
  decide +kernel

theorem step146385 : Forces 13 101 11 [1,4,0,10,8,0,7,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224924
  decide +kernel

theorem step146386 : Forces 13 101 11 [1,4,0,0,8,10,7,6,0,3,9,2] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step146387 : Forces 13 101 11 [1,4,0,0,8,0,7,6,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step85105 : Forces 13 101 10 [1,4,0,0,8,0,7,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146384⟩, step146385⟩, True.intro⟩, step146386⟩, True.intro⟩, True.intro⟩, step146387⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40918 : Forces 13 101 9 [1,4,0,0,8,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85101⟩, step85102⟩, True.intro⟩, step85103⟩, True.intro⟩, True.intro⟩, step85104⟩, True.intro⟩, step85105⟩, True.intro⟩
  decide +kernel

theorem step85106 : Forces 13 101 10 [1,4,0,0,0,8,7,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step85107 : Forces 13 101 10 [1,4,9,0,0,8,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step146388 : Forces 13 101 11 [1,4,0,9,0,8,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146389 : Forces 13 101 11 [1,4,10,9,0,8,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224925 : Forces 13 101 12 [1,4,0,9,10,8,7,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224926 : Forces 13 101 12 [1,4,11,9,10,8,7,6,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224927 : Forces 13 101 12 [1,4,0,9,10,8,7,6,11,3,0,2] [] Required := by
  refine collision 3 6 6 10 27 ?_
  decide +kernel

theorem step224928 : Forces 13 101 12 [1,4,0,9,10,8,7,6,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146390 : Forces 13 101 11 [1,4,0,9,10,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224927⟩, True.intro⟩, step224928⟩, True.intro⟩
  decide +kernel

theorem step146391 : Forces 13 101 11 [1,4,0,9,0,8,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146392 : Forces 13 101 11 [1,4,0,9,0,8,7,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85108 : Forces 13 101 10 [1,4,0,9,0,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146389⟩, True.intro⟩, step146390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146391⟩, True.intro⟩, step146392⟩, True.intro⟩
  decide +kernel

theorem step146393 : Forces 13 101 11 [1,4,0,0,9,8,7,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146394 : Forces 13 101 11 [1,4,10,0,9,8,7,6,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step224929 : Forces 13 101 12 [1,4,0,10,9,8,7,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224930 : Forces 13 101 12 [1,4,11,10,9,8,7,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step224931 : Forces 13 101 12 [1,4,0,10,9,8,7,6,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224932 : Forces 13 101 12 [1,4,0,10,9,8,7,6,0,3,11,2] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step146395 : Forces 13 101 11 [1,4,0,10,9,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224931⟩, True.intro⟩, step224932⟩, True.intro⟩
  decide +kernel

theorem step146396 : Forces 13 101 11 [1,4,0,0,9,8,7,6,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step146397 : Forces 13 101 11 [1,4,0,0,9,8,7,6,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step85109 : Forces 13 101 10 [1,4,0,0,9,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146394⟩, step146395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146396⟩, True.intro⟩, step146397⟩, True.intro⟩
  decide +kernel

theorem step85110 : Forces 13 101 10 [1,4,0,0,0,8,7,6,9,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step85111 : Forces 13 101 10 [1,4,0,0,0,8,7,6,0,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step40919 : Forces 13 101 9 [1,4,0,0,0,8,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85107⟩, step85108⟩, step85109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85110⟩, True.intro⟩, step85111⟩, True.intro⟩
  decide +kernel

theorem step40920 : Forces 13 101 9 [1,4,0,0,0,0,7,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step40921 : Forces 13 101 9 [1,4,0,0,0,0,7,6,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step18407 : Forces 13 101 8 [1,4,0,0,0,0,7,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40916⟩, step40917⟩, step40918⟩, step40919⟩, True.intro⟩, True.intro⟩, step40920⟩, True.intro⟩, step40921⟩, True.intro⟩
  decide +kernel

theorem step18408 : Forces 13 101 8 [1,4,0,0,0,0,0,6,7,3,0,2] [] Required := by
  refine priced 9998 [(265,p 0xc98b50c5a462d05d554f34518828c2),(620,p 0xc98b50c5a462d05533cd2c518828c2),(442,p 0x64c5a862d244f34b24318818c2),(266,p 0x1a294a)] ?_
  decide +kernel

end Pure13L101

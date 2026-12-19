import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29092 : Forces 13 101 9 [1,4,0,0,7,6,0,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step29093 : Forces 13 101 9 [1,4,8,0,7,6,0,0,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step61835 : Forces 13 101 10 [1,4,0,8,7,6,0,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step61836 : Forces 13 101 10 [1,4,9,8,7,6,0,0,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61837 : Forces 13 101 10 [1,4,0,8,7,6,9,0,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step61838 : Forces 13 101 10 [1,4,0,8,7,6,0,9,0,2,0,3] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(417,p 0x3262d429291e39cc)] ?_
  decide +kernel

theorem step61839 : Forces 13 101 10 [1,4,0,8,7,6,0,0,9,2,0,3] [] Required := by
  refine priced 10003 [(345,p 0x3262d4316932a94730839439c834518828c2),(345,p 0x3262d431692aa90730739439c82c418820c2),(230,p 0x19316a18b49544739839ca2c418820c2),(632,p 0x19316a18b49544739839ca24318818c2)] ?_
  decide +kernel

theorem step61840 : Forces 13 101 10 [1,4,0,8,7,6,0,0,0,2,9,3] [] Required := by
  refine priced 8 [(1,p 0x65544839839ca2c418820c2),(1,p 0x1544739c18c6),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step29094 : Forces 13 101 9 [1,4,0,8,7,6,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61837⟩, step61838⟩, step61839⟩, True.intro⟩, step61840⟩, True.intro⟩
  decide +kernel

theorem step61841 : Forces 13 101 10 [1,4,0,0,7,6,8,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step61842 : Forces 13 101 10 [1,4,9,0,7,6,8,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step61843 : Forces 13 101 10 [1,4,0,9,7,6,8,0,0,2,0,3] [] Required := by
  refine priced 10000 [(294,p 0x3262d46592907148308414420834618830c2),(882,p 0x19316a32a908388418420a2c418820c2),(295,p 0xc98b51544841c18c6),(294,p 0x19316a2a4210)] ?_
  decide +kernel

theorem step61844 : Forces 13 101 10 [1,4,0,0,7,6,8,9,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61845 : Forces 13 101 10 [1,4,0,0,7,6,8,0,9,2,0,3] [] Required := by
  refine priced 10000 [(476,p 0x3262d4316932620e29061482913c618830c2),(238,p 0xc98b50c5a4a90838d24318818c2),(953,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step61846 : Forces 13 101 10 [1,4,0,0,7,6,8,0,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step29095 : Forces 13 101 9 [1,4,0,0,7,6,8,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61842⟩, step61843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61844⟩, step61845⟩, True.intro⟩, step61846⟩, True.intro⟩
  decide +kernel

theorem step61847 : Forces 13 101 10 [1,4,0,0,7,6,0,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61848 : Forces 13 101 10 [1,4,9,0,7,6,0,8,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step61849 : Forces 13 101 10 [1,4,0,9,7,6,0,8,0,2,0,3] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step61850 : Forces 13 101 10 [1,4,0,0,7,6,9,8,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61851 : Forces 13 101 10 [1,4,0,0,7,6,0,8,9,2,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step114578 : Forces 13 101 11 [1,4,0,0,7,6,0,8,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step114579 : Forces 13 101 11 [1,4,10,0,7,6,0,8,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step434264 : Forces 13 101 16 [1,4,0,10,7,6,0,8,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step434265 : Forces 13 101 16 [1,4,15,10,7,6,0,8,0,2,9,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0a90730839439c8)] ?_
  decide +kernel

theorem step434266 : Forces 13 101 16 [1,4,0,10,7,6,15,8,0,2,9,3] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step434267 : Forces 13 101 16 [1,4,0,10,7,6,0,8,15,2,9,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step409028 : Forces 13 101 15 [1,4,0,10,7,6,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step434264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434266⟩, True.intro⟩, step434267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359021 : Forces 13 101 14 [1,4,0,10,7,6,0,8,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409028
  decide +kernel

theorem step270480 : Forces 13 101 13 [1,4,0,10,7,6,0,8,0,2,9,3] [] Required := by
  refine advance 4 6 ?_ step359021
  decide +kernel

theorem step182722 : Forces 13 101 12 [1,4,0,10,7,6,0,8,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270480
  decide +kernel

theorem step114580 : Forces 13 101 11 [1,4,0,10,7,6,0,8,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182722
  decide +kernel

theorem step114581 : Forces 13 101 11 [1,4,0,0,7,6,10,8,0,2,9,3] [] Required := by
  refine priced 10000 [(1667,p 0xa94940d1c318818c2),(1666,p 0x14948d1c318818c2)] ?_
  decide +kernel

theorem step114582 : Forces 13 101 11 [1,4,0,0,7,6,0,8,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61852 : Forces 13 101 10 [1,4,0,0,7,6,0,8,0,2,9,3] [] Required := by
  refine splitGap ?_ step114578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114579⟩, step114580⟩, True.intro⟩, True.intro⟩, step114581⟩, True.intro⟩, step114582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29096 : Forces 13 101 9 [1,4,0,0,7,6,0,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61848⟩, step61849⟩, True.intro⟩, True.intro⟩, step61850⟩, True.intro⟩, step61851⟩, True.intro⟩, step61852⟩, True.intro⟩
  decide +kernel

theorem step29097 : Forces 13 101 9 [1,4,0,0,7,6,0,0,8,2,0,3] [] Required := by
  refine priced 9999 [(103,p 0x64c5a862d265928e614728f34618830c2),(464,p 0x64c5a862d265528e612728f34618830c2),(309,p 0x64c5a862d254f1ce60e728d24318818c2),(258,p 0x64c5a862d254f1ce60e728b24318818c2),(309,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step29098 : Forces 13 101 9 [1,4,0,0,7,6,0,0,0,2,8,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step13356 : Forces 13 101 8 [1,4,0,0,7,6,0,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29093⟩, step29094⟩, True.intro⟩, True.intro⟩, step29095⟩, step29096⟩, step29097⟩, True.intro⟩, step29098⟩, True.intro⟩
  decide +kernel

theorem step29099 : Forces 13 101 9 [1,4,0,0,0,6,7,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step29100 : Forces 13 101 9 [1,4,8,0,0,6,7,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step61853 : Forces 13 101 10 [1,4,0,8,0,6,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61854 : Forces 13 101 10 [1,4,9,8,0,6,7,0,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step114583 : Forces 13 101 11 [1,4,0,8,9,6,7,0,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step114584 : Forces 13 101 11 [1,4,10,8,9,6,7,0,0,2,0,3] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step114585 : Forces 13 101 11 [1,4,0,8,9,6,7,10,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step114586 : Forces 13 101 11 [1,4,0,8,9,6,7,0,10,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step114587 : Forces 13 101 11 [1,4,0,8,9,6,7,0,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61855 : Forces 13 101 10 [1,4,0,8,9,6,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step114583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114585⟩, step114586⟩, True.intro⟩, step114587⟩, True.intro⟩
  decide +kernel

theorem step114588 : Forces 13 101 11 [1,4,0,8,0,6,7,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114589 : Forces 13 101 11 [1,4,10,8,0,6,7,9,0,2,0,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step114590 : Forces 13 101 11 [1,4,0,8,10,6,7,9,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114591 : Forces 13 101 11 [1,4,0,8,0,6,7,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114592 : Forces 13 101 11 [1,4,0,8,0,6,7,9,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61856 : Forces 13 101 10 [1,4,0,8,0,6,7,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114589⟩, True.intro⟩, step114590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114591⟩, True.intro⟩, step114592⟩, True.intro⟩
  decide +kernel

theorem step61857 : Forces 13 101 10 [1,4,0,8,0,6,7,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114593 : Forces 13 101 11 [1,4,0,8,0,6,7,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114594 : Forces 13 101 11 [1,4,10,8,0,6,7,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114595 : Forces 13 101 11 [1,4,0,8,10,6,7,0,0,2,9,3] [] Required := by
  refine priced 10002 [(1667,p 0x1954841c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step434268 : Forces 13 101 16 [1,4,0,8,0,6,7,10,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434269 : Forces 13 101 16 [1,4,15,8,0,6,7,10,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434270 : Forces 13 101 16 [1,4,0,8,15,6,7,10,0,2,9,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step434271 : Forces 13 101 16 [1,4,0,8,0,6,7,10,15,2,9,3] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step409029 : Forces 13 101 15 [1,4,0,8,0,6,7,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step434268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434269⟩, True.intro⟩, step434270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359022 : Forces 13 101 14 [1,4,0,8,0,6,7,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409029
  decide +kernel

theorem step270481 : Forces 13 101 13 [1,4,0,8,0,6,7,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step359022
  decide +kernel

theorem step182723 : Forces 13 101 12 [1,4,0,8,0,6,7,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270481
  decide +kernel

theorem step114596 : Forces 13 101 11 [1,4,0,8,0,6,7,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182723
  decide +kernel

theorem step114597 : Forces 13 101 11 [1,4,0,8,0,6,7,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61858 : Forces 13 101 10 [1,4,0,8,0,6,7,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114594⟩, True.intro⟩, step114595⟩, True.intro⟩, True.intro⟩, step114596⟩, step114597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29101 : Forces 13 101 9 [1,4,0,8,0,6,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61854⟩, True.intro⟩, step61855⟩, True.intro⟩, True.intro⟩, step61856⟩, step61857⟩, True.intro⟩, step61858⟩, True.intro⟩
  decide +kernel

theorem step61859 : Forces 13 101 10 [1,4,0,0,8,6,7,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step61860 : Forces 13 101 10 [1,4,9,0,8,6,7,0,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step61861 : Forces 13 101 10 [1,4,0,9,8,6,7,0,0,2,0,3] [] Required := by
  refine priced 10002 [(244,p 0x3262d4659310716830a41442083c718838c2),(732,p 0xc98b51954841c420c24418820c2),(609,p 0xc98b51544841c420c1c318818c2),(122,p 0x3262d454842018c6)] ?_
  decide +kernel

theorem step61862 : Forces 13 101 10 [1,4,0,0,8,6,7,9,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61863 : Forces 13 101 10 [1,4,0,0,8,6,7,0,9,2,0,3] [] Required := by
  refine priced 10000 [(476,p 0x3262d4316932620e29061482913c618830c2),(238,p 0xc98b50c5a4a90838d24318818c2),(953,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step61864 : Forces 13 101 10 [1,4,0,0,8,6,7,0,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step29102 : Forces 13 101 9 [1,4,0,0,8,6,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61860⟩, step61861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61862⟩, step61863⟩, True.intro⟩, step61864⟩, True.intro⟩
  decide +kernel

theorem step61865 : Forces 13 101 10 [1,4,0,0,0,6,7,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step61866 : Forces 13 101 10 [1,4,9,0,0,6,7,8,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step114598 : Forces 13 101 11 [1,4,0,9,0,6,7,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114599 : Forces 13 101 11 [1,4,10,9,0,6,7,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114600 : Forces 13 101 11 [1,4,0,9,10,6,7,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step114601 : Forces 13 101 11 [1,4,0,9,0,6,7,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114602 : Forces 13 101 11 [1,4,0,9,0,6,7,8,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61867 : Forces 13 101 10 [1,4,0,9,0,6,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114599⟩, True.intro⟩, step114600⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114601⟩, True.intro⟩, step114602⟩, True.intro⟩
  decide +kernel

theorem step61868 : Forces 13 101 10 [1,4,0,0,9,6,7,8,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61869 : Forces 13 101 10 [1,4,0,0,0,6,7,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step61870 : Forces 13 101 10 [1,4,0,0,0,6,7,8,0,2,9,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step29103 : Forces 13 101 9 [1,4,0,0,0,6,7,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61866⟩, step61867⟩, step61868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61869⟩, True.intro⟩, step61870⟩, True.intro⟩
  decide +kernel

theorem step29104 : Forces 13 101 9 [1,4,0,0,0,6,7,0,8,2,0,3] [] Required := by
  refine priced 10002 [(455,p 0x64c5a862d254a41c420c3cf2c418820c2),(454,p 0x64c5a862d254a41c420c3cf24418820c2),(455,p 0x64c5a862d254a41c420c3cd24418820c2),(454,p 0x64c5a842103491c318818c2)] ?_
  decide +kernel

theorem step29105 : Forces 13 101 9 [1,4,0,0,0,6,7,0,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step13357 : Forces 13 101 8 [1,4,0,0,0,6,7,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29100⟩, step29101⟩, step29102⟩, True.intro⟩, True.intro⟩, step29103⟩, step29104⟩, True.intro⟩, step29105⟩, True.intro⟩
  decide +kernel

theorem step29106 : Forces 13 101 9 [1,4,0,0,0,6,0,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61871 : Forces 13 101 10 [1,4,8,0,0,6,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step61872 : Forces 13 101 10 [1,4,8,9,0,6,0,7,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step114603 : Forces 13 101 11 [1,4,8,0,9,6,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114604 : Forces 13 101 11 [1,4,8,10,9,6,0,7,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step114605 : Forces 13 101 11 [1,4,8,0,9,6,10,7,0,2,0,3] [] Required := by
  refine priced 10002 [(556,p 0x64c5a8c94940a49c68a41852082902),(555,p 0xc98b5152928162106),(1111,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step114606 : Forces 13 101 11 [1,4,8,0,9,6,0,7,10,2,0,3] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step114607 : Forces 13 101 11 [1,4,8,0,9,6,0,7,0,2,10,3] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step61873 : Forces 13 101 10 [1,4,8,0,9,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114604⟩, True.intro⟩, True.intro⟩, step114605⟩, True.intro⟩, step114606⟩, True.intro⟩, step114607⟩, True.intro⟩
  decide +kernel

theorem step61874 : Forces 13 101 10 [1,4,8,0,0,6,9,7,0,2,0,3] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d454a4a07922106)] ?_
  decide +kernel

theorem step61875 : Forces 13 101 10 [1,4,8,0,0,6,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e62689041862083102),(104,p 0x3262d4316918b41728e62678e41862083102),(48,p 0x3262d4316918b41728e62278e41862083102),(19,p 0x3262d4316918b41720e62278e41852082902),(200,p 0x3262d4316918b41720e62268c41852082902),(200,p 0x3262d4316918b41520e62268c41852082902),(19,p 0x3262d4316916b41520e62268c41852082902),(19,p 0x3262d4316916b41120e61e68a41852082902),(57,p 0x3262d4316916b41120e61e58a41842082102),(38,p 0x19316a18b49120e61e58a41842082102),(19,p 0xc98b51120e61a58a41842082102),(915,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step61876 : Forces 13 101 10 [1,4,8,0,0,6,0,7,0,2,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step29107 : Forces 13 101 9 [1,4,8,0,0,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61872⟩, step61873⟩, True.intro⟩, step61874⟩, True.intro⟩, step61875⟩, True.intro⟩, step61876⟩, True.intro⟩
  decide +kernel

theorem step61877 : Forces 13 101 10 [1,4,0,8,0,6,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61878 : Forces 13 101 10 [1,4,9,8,0,6,0,7,0,2,0,3] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step114608 : Forces 13 101 11 [1,4,0,8,9,6,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114609 : Forces 13 101 11 [1,4,10,8,9,6,0,7,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step114610 : Forces 13 101 11 [1,4,0,8,9,6,10,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step114611 : Forces 13 101 11 [1,4,0,8,9,6,0,7,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step114612 : Forces 13 101 11 [1,4,0,8,9,6,0,7,0,2,10,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step61879 : Forces 13 101 10 [1,4,0,8,9,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114610⟩, True.intro⟩, step114611⟩, True.intro⟩, step114612⟩, True.intro⟩
  decide +kernel

theorem step114613 : Forces 13 101 11 [1,4,0,8,0,6,9,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114614 : Forces 13 101 11 [1,4,10,8,0,6,9,7,0,2,0,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step114615 : Forces 13 101 11 [1,4,0,8,10,6,9,7,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114616 : Forces 13 101 11 [1,4,0,8,0,6,9,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114617 : Forces 13 101 11 [1,4,0,8,0,6,9,7,0,2,10,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step61880 : Forces 13 101 10 [1,4,0,8,0,6,9,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114614⟩, True.intro⟩, step114615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114616⟩, True.intro⟩, step114617⟩, True.intro⟩
  decide +kernel

theorem step61881 : Forces 13 101 10 [1,4,0,8,0,6,0,7,9,2,0,3] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step114618 : Forces 13 101 11 [1,4,0,8,0,6,0,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114619 : Forces 13 101 11 [1,4,10,8,0,6,0,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359023 : Forces 13 101 14 [1,4,0,8,10,6,0,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359024 : Forces 13 101 14 [1,4,13,8,10,6,0,7,0,2,9,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step434272 : Forces 13 101 16 [1,4,0,8,10,6,13,7,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434273 : Forces 13 101 16 [1,4,15,8,10,6,13,7,0,2,9,3] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step434274 : Forces 13 101 16 [1,4,0,8,10,6,13,7,15,2,9,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step409030 : Forces 13 101 15 [1,4,0,8,10,6,13,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step434272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359025 : Forces 13 101 14 [1,4,0,8,10,6,13,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409030
  decide +kernel

theorem step359026 : Forces 13 101 14 [1,4,0,8,10,6,0,7,13,2,9,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step270482 : Forces 13 101 13 [1,4,0,8,10,6,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359025⟩, True.intro⟩, step359026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182724 : Forces 13 101 12 [1,4,0,8,10,6,0,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270482
  decide +kernel

theorem step114620 : Forces 13 101 11 [1,4,0,8,10,6,0,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182724
  decide +kernel

theorem step359027 : Forces 13 101 14 [1,4,0,8,0,6,10,7,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359028 : Forces 13 101 14 [1,4,13,8,0,6,10,7,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step434275 : Forces 13 101 16 [1,4,0,8,13,6,10,7,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434276 : Forces 13 101 16 [1,4,15,8,13,6,10,7,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434277 : Forces 13 101 16 [1,4,0,8,13,6,10,7,15,2,9,3] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step409031 : Forces 13 101 15 [1,4,0,8,13,6,10,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step434275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359029 : Forces 13 101 14 [1,4,0,8,13,6,10,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409031
  decide +kernel

theorem step359030 : Forces 13 101 14 [1,4,0,8,0,6,10,7,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step270483 : Forces 13 101 13 [1,4,0,8,0,6,10,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step359027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359028⟩, True.intro⟩, step359029⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182725 : Forces 13 101 12 [1,4,0,8,0,6,10,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270483
  decide +kernel

theorem step114621 : Forces 13 101 11 [1,4,0,8,0,6,10,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182725
  decide +kernel

theorem step114622 : Forces 13 101 11 [1,4,0,8,0,6,0,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61882 : Forces 13 101 10 [1,4,0,8,0,6,0,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114619⟩, True.intro⟩, step114620⟩, True.intro⟩, step114621⟩, True.intro⟩, step114622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29108 : Forces 13 101 9 [1,4,0,8,0,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61878⟩, True.intro⟩, step61879⟩, True.intro⟩, step61880⟩, True.intro⟩, step61881⟩, True.intro⟩, step61882⟩, True.intro⟩
  decide +kernel

theorem step61883 : Forces 13 101 10 [1,4,0,0,8,6,0,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step61884 : Forces 13 101 10 [1,4,9,0,8,6,0,7,0,2,0,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step114623 : Forces 13 101 11 [1,4,0,9,8,6,0,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114624 : Forces 13 101 11 [1,4,10,9,8,6,0,7,0,2,0,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step114625 : Forces 13 101 11 [1,4,0,9,8,6,10,7,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step114626 : Forces 13 101 11 [1,4,0,9,8,6,0,7,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step182726 : Forces 13 101 12 [1,4,0,9,8,6,0,7,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step182727 : Forces 13 101 12 [1,4,11,9,8,6,0,7,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182728 : Forces 13 101 12 [1,4,0,9,8,6,11,7,0,2,10,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step182729 : Forces 13 101 12 [1,4,0,9,8,6,0,7,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114627 : Forces 13 101 11 [1,4,0,9,8,6,0,7,0,2,10,3] [] Required := by
  refine splitGap ?_ step182726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182728⟩, True.intro⟩, step182729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61885 : Forces 13 101 10 [1,4,0,9,8,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114625⟩, True.intro⟩, step114626⟩, True.intro⟩, step114627⟩, True.intro⟩
  decide +kernel

theorem step61886 : Forces 13 101 10 [1,4,0,0,8,6,9,7,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61887 : Forces 13 101 10 [1,4,0,0,8,6,0,7,9,2,0,3] [] Required := by
  refine priced 17 [(1,p 0x3262d4316918b41524e610728d34518828c2),(1,p 0x3262d4316918b41324e610728d2c418820c2)] ?_
  decide +kernel

theorem step61888 : Forces 13 101 10 [1,4,0,0,8,6,0,7,0,2,9,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step29109 : Forces 13 101 9 [1,4,0,0,8,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61884⟩, step61885⟩, True.intro⟩, True.intro⟩, step61886⟩, True.intro⟩, step61887⟩, True.intro⟩, step61888⟩, True.intro⟩
  decide +kernel

theorem step61889 : Forces 13 101 10 [1,4,0,0,0,6,8,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step61890 : Forces 13 101 10 [1,4,9,0,0,6,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step114628 : Forces 13 101 11 [1,4,0,9,0,6,8,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114629 : Forces 13 101 11 [1,4,10,9,0,6,8,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114630 : Forces 13 101 11 [1,4,0,9,10,6,8,7,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step114631 : Forces 13 101 11 [1,4,0,9,0,6,8,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114632 : Forces 13 101 11 [1,4,0,9,0,6,8,7,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61891 : Forces 13 101 10 [1,4,0,9,0,6,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114629⟩, True.intro⟩, step114630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114631⟩, True.intro⟩, step114632⟩, True.intro⟩
  decide +kernel

theorem step61892 : Forces 13 101 10 [1,4,0,0,9,6,8,7,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step61893 : Forces 13 101 10 [1,4,0,0,0,6,8,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step61894 : Forces 13 101 10 [1,4,0,0,0,6,8,7,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step29110 : Forces 13 101 9 [1,4,0,0,0,6,8,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61890⟩, step61891⟩, step61892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61893⟩, True.intro⟩, step61894⟩, True.intro⟩
  decide +kernel

theorem step29111 : Forces 13 101 9 [1,4,0,0,0,6,0,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61895 : Forces 13 101 10 [1,4,0,0,0,6,0,7,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step61896 : Forces 13 101 10 [1,4,9,0,0,6,0,7,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step270484 : Forces 13 101 13 [1,4,0,9,0,6,0,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step270485 : Forces 13 101 13 [1,4,12,9,0,6,0,7,0,2,8,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step409032 : Forces 13 101 15 [1,4,0,9,12,6,0,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step409033 : Forces 13 101 15 [1,4,14,9,12,6,0,7,0,2,8,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step409034 : Forces 13 101 15 [1,4,0,9,12,6,14,7,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step409035 : Forces 13 101 15 [1,4,0,9,12,6,0,7,14,2,8,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step359031 : Forces 13 101 14 [1,4,0,9,12,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409034⟩, True.intro⟩, step409035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270486 : Forces 13 101 13 [1,4,0,9,12,6,0,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359031
  decide +kernel

theorem step409036 : Forces 13 101 15 [1,4,0,9,0,6,12,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409037 : Forces 13 101 15 [1,4,14,9,0,6,12,7,0,2,8,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step434278 : Forces 13 101 16 [1,4,0,9,14,6,12,7,0,2,8,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434279 : Forces 13 101 16 [1,4,15,9,14,6,12,7,0,2,8,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434280 : Forces 13 101 16 [1,4,0,9,14,6,12,7,15,2,8,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step409038 : Forces 13 101 15 [1,4,0,9,14,6,12,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step434278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409039 : Forces 13 101 15 [1,4,0,9,0,6,12,7,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step359032 : Forces 13 101 14 [1,4,0,9,0,6,12,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409037⟩, True.intro⟩, step409038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270487 : Forces 13 101 13 [1,4,0,9,0,6,12,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359032
  decide +kernel

theorem step270488 : Forces 13 101 13 [1,4,0,9,0,6,0,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step182730 : Forces 13 101 12 [1,4,0,9,0,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270485⟩, True.intro⟩, step270486⟩, True.intro⟩, step270487⟩, True.intro⟩, step270488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114633 : Forces 13 101 11 [1,4,0,9,0,6,0,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182730
  decide +kernel

theorem step61897 : Forces 13 101 10 [1,4,0,9,0,6,0,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114633
  decide +kernel

theorem step270489 : Forces 13 101 13 [1,4,0,0,9,6,0,7,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step270490 : Forces 13 101 13 [1,4,12,0,9,6,0,7,0,2,8,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step409040 : Forces 13 101 15 [1,4,0,12,9,6,0,7,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step445239 : Forces 13 101 17 [1,4,14,12,9,6,0,7,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445240 : Forces 13 101 17 [1,4,14,12,9,6,16,7,0,2,8,3] [] Required := by
  refine collision 0 4 4 7 31 ?_
  decide +kernel

theorem step445241 : Forces 13 101 17 [1,4,14,12,9,6,0,7,16,2,8,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step434281 : Forces 13 101 16 [1,4,14,12,9,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step445239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445240⟩, True.intro⟩, step445241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409041 : Forces 13 101 15 [1,4,14,12,9,6,0,7,0,2,8,3] [] Required := by
  refine advance 4 6 ?_ step434281
  decide +kernel

theorem step409042 : Forces 13 101 15 [1,4,0,12,9,6,14,7,0,2,8,3] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step409043 : Forces 13 101 15 [1,4,0,12,9,6,0,7,14,2,8,3] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step359033 : Forces 13 101 14 [1,4,0,12,9,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step409040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409042⟩, True.intro⟩, step409043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270491 : Forces 13 101 13 [1,4,0,12,9,6,0,7,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359033
  decide +kernel

theorem step270492 : Forces 13 101 13 [1,4,0,0,9,6,12,7,0,2,8,3] [] Required := by
  refine priced 10000 [(1111,p 0xb94940d1c318818c2),(2222,p 0x14948b1c318818c2),(2223,p 0x2108)] ?_
  decide +kernel

theorem step270493 : Forces 13 101 13 [1,4,0,0,9,6,0,7,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step182731 : Forces 13 101 12 [1,4,0,0,9,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step270489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270490⟩, step270491⟩, True.intro⟩, True.intro⟩, step270492⟩, True.intro⟩, step270493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114634 : Forces 13 101 11 [1,4,0,0,9,6,0,7,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182731
  decide +kernel

theorem step61898 : Forces 13 101 10 [1,4,0,0,9,6,0,7,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114634
  decide +kernel

theorem step61899 : Forces 13 101 10 [1,4,0,0,0,6,9,7,0,2,8,3] [] Required := by
  refine priced 1 [(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step61900 : Forces 13 101 10 [1,4,0,0,0,6,0,7,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29112 : Forces 13 101 9 [1,4,0,0,0,6,0,7,0,2,8,3] [] Required := by
  refine splitGap ?_ step61895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61896⟩, step61897⟩, step61898⟩, True.intro⟩, step61899⟩, True.intro⟩, step61900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13358 : Forces 13 101 8 [1,4,0,0,0,6,0,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29107⟩, step29108⟩, step29109⟩, True.intro⟩, step29110⟩, True.intro⟩, step29111⟩, True.intro⟩, step29112⟩, True.intro⟩
  decide +kernel

theorem step13359 : Forces 13 101 8 [1,4,0,0,0,6,0,0,7,2,0,3] [] Required := by
  refine priced 10002 [(135,p 0xc98b50c5a4caa51cc4cf34618830c2),(61,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(649,p 0xc98b50c5a4aa641cc3cd2c418820c2),(49,p 0xc98b50c5a4aa639cc3cd2c418820c2),(61,p 0xc98b50c5a4aa639cc3cd24418820c2),(587,p 0xc98b50c5a4aa639cc3cd24318818c2),(61,p 0xc98b50c5a4aa639cc3cb24318818c2),(37,p 0x64b5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step13360 : Forces 13 101 8 [1,4,0,0,0,6,0,0,0,2,7,3] [] Required := by
  refine priced 10002 [(1071,p 0x32aa241cc3cd24418820c2),(358,p 0x32aa241cc3cd24318818c2),(357,p 0x2a8a239cc3491c318818c2),(357,p 0xaa239ce3491c318818c2),(1428,p 0x111ce7162108)] ?_
  decide +kernel

theorem step13361 : Forces 13 101 8 [1,4,0,0,0,0,6,0,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13362 : Forces 13 101 8 [1,4,7,0,0,0,6,0,0,2,0,3] [] Required := by
  refine priced 9998 [(213,p 0xc98b51954a41c9a278a41852082902),(425,p 0xc98b51954a41c8a268a41852082902),(319,p 0xc98b51954a41c8a258a41842082102),(1064,p 0x3262d455121071e6922106)] ?_
  decide +kernel

end Pure13L101

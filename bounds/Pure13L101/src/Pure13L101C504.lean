import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29148 : Forces 13 101 9 [1,4,0,7,0,0,0,6,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step29149 : Forces 13 101 9 [1,4,8,7,0,0,0,6,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0aa288e520528c2944),(588,p 0xc98b51729282289e3148),(589,p 0x3262d429292279a2948)] ?_
  decide +kernel

theorem step61985 : Forces 13 101 10 [1,4,0,7,8,0,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step61986 : Forces 13 101 10 [1,4,9,7,8,0,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step61987 : Forces 13 101 10 [1,4,0,7,8,9,0,6,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step61988 : Forces 13 101 10 [1,4,0,7,8,0,9,6,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step61989 : Forces 13 101 10 [1,4,0,7,8,0,0,6,9,2,0,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step114735 : Forces 13 101 11 [1,4,0,7,8,0,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step114736 : Forces 13 101 11 [1,4,10,7,8,0,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359054 : Forces 13 101 14 [1,4,0,7,8,10,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359055 : Forces 13 101 14 [1,4,13,7,8,10,0,6,0,2,9,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step445261 : Forces 13 101 17 [1,4,0,7,8,10,13,6,0,2,9,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445262 : Forces 13 101 17 [1,4,16,7,8,10,13,6,0,2,9,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step445263 : Forces 13 101 17 [1,4,0,7,8,10,13,6,16,2,9,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step434308 : Forces 13 101 16 [1,4,0,7,8,10,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step445261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409082 : Forces 13 101 15 [1,4,0,7,8,10,13,6,0,2,9,3] [] Required := by
  refine advance 3 5 ?_ step434308
  decide +kernel

theorem step359056 : Forces 13 101 14 [1,4,0,7,8,10,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409082
  decide +kernel

theorem step359057 : Forces 13 101 14 [1,4,0,7,8,10,0,6,13,2,9,3] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step270525 : Forces 13 101 13 [1,4,0,7,8,10,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359056⟩, True.intro⟩, step359057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182769 : Forces 13 101 12 [1,4,0,7,8,10,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270525
  decide +kernel

theorem step114737 : Forces 13 101 11 [1,4,0,7,8,10,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182769
  decide +kernel

theorem step114738 : Forces 13 101 11 [1,4,0,7,8,0,10,6,0,2,9,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e44831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step114739 : Forces 13 101 11 [1,4,0,7,8,0,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61990 : Forces 13 101 10 [1,4,0,7,8,0,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114736⟩, True.intro⟩, True.intro⟩, step114737⟩, step114738⟩, True.intro⟩, step114739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29150 : Forces 13 101 9 [1,4,0,7,8,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step61985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61986⟩, True.intro⟩, True.intro⟩, step61987⟩, step61988⟩, True.intro⟩, step61989⟩, True.intro⟩, step61990⟩, True.intro⟩
  decide +kernel

theorem step61991 : Forces 13 101 10 [1,4,0,7,0,8,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step61992 : Forces 13 101 10 [1,4,9,7,0,8,0,6,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step114740 : Forces 13 101 11 [1,4,0,7,9,8,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step114741 : Forces 13 101 11 [1,4,10,7,9,8,0,6,0,2,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step114742 : Forces 13 101 11 [1,4,0,7,9,8,10,6,0,2,0,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step114743 : Forces 13 101 11 [1,4,0,7,9,8,0,6,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step182770 : Forces 13 101 12 [1,4,0,7,9,8,0,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step182771 : Forces 13 101 12 [1,4,11,7,9,8,0,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step182772 : Forces 13 101 12 [1,4,0,7,9,8,11,6,0,2,10,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step182773 : Forces 13 101 12 [1,4,0,7,9,8,0,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114744 : Forces 13 101 11 [1,4,0,7,9,8,0,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182772⟩, True.intro⟩, step182773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61993 : Forces 13 101 10 [1,4,0,7,9,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114742⟩, True.intro⟩, step114743⟩, True.intro⟩, step114744⟩, True.intro⟩
  decide +kernel

theorem step114745 : Forces 13 101 11 [1,4,0,7,0,8,9,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114746 : Forces 13 101 11 [1,4,10,7,0,8,9,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114747 : Forces 13 101 11 [1,4,0,7,10,8,9,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114748 : Forces 13 101 11 [1,4,0,7,0,8,9,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114749 : Forces 13 101 11 [1,4,0,7,0,8,9,6,0,2,10,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step61994 : Forces 13 101 10 [1,4,0,7,0,8,9,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114746⟩, True.intro⟩, step114747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114748⟩, True.intro⟩, step114749⟩, True.intro⟩
  decide +kernel

theorem step61995 : Forces 13 101 10 [1,4,0,7,0,8,0,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114750 : Forces 13 101 11 [1,4,0,7,0,8,0,6,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step114751 : Forces 13 101 11 [1,4,10,7,0,8,0,6,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step359058 : Forces 13 101 14 [1,4,0,7,10,8,0,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step359059 : Forces 13 101 14 [1,4,13,7,10,8,0,6,0,2,9,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step434309 : Forces 13 101 16 [1,4,0,7,10,8,13,6,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434310 : Forces 13 101 16 [1,4,15,7,10,8,13,6,0,2,9,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step434311 : Forces 13 101 16 [1,4,0,7,10,8,13,6,15,2,9,3] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step409083 : Forces 13 101 15 [1,4,0,7,10,8,13,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step434309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359060 : Forces 13 101 14 [1,4,0,7,10,8,13,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409083
  decide +kernel

theorem step359061 : Forces 13 101 14 [1,4,0,7,10,8,0,6,13,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step270526 : Forces 13 101 13 [1,4,0,7,10,8,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359059⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359060⟩, True.intro⟩, step359061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182774 : Forces 13 101 12 [1,4,0,7,10,8,0,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270526
  decide +kernel

theorem step114752 : Forces 13 101 11 [1,4,0,7,10,8,0,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182774
  decide +kernel

theorem step359062 : Forces 13 101 14 [1,4,0,7,0,8,10,6,0,2,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step359063 : Forces 13 101 14 [1,4,13,7,0,8,10,6,0,2,9,3] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step434312 : Forces 13 101 16 [1,4,0,7,13,8,10,6,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434313 : Forces 13 101 16 [1,4,15,7,13,8,10,6,0,2,9,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step434314 : Forces 13 101 16 [1,4,0,7,13,8,10,6,15,2,9,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step409084 : Forces 13 101 15 [1,4,0,7,13,8,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step434312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359064 : Forces 13 101 14 [1,4,0,7,13,8,10,6,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409084
  decide +kernel

theorem step359065 : Forces 13 101 14 [1,4,0,7,0,8,10,6,13,2,9,3] [] Required := by
  refine collision 5 8 8 11 24 ?_
  decide +kernel

theorem step270527 : Forces 13 101 13 [1,4,0,7,0,8,10,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step359062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359063⟩, True.intro⟩, step359064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182775 : Forces 13 101 12 [1,4,0,7,0,8,10,6,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270527
  decide +kernel

theorem step114753 : Forces 13 101 11 [1,4,0,7,0,8,10,6,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182775
  decide +kernel

theorem step114754 : Forces 13 101 11 [1,4,0,7,0,8,0,6,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61996 : Forces 13 101 10 [1,4,0,7,0,8,0,6,0,2,9,3] [] Required := by
  refine splitGap ?_ step114750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114751⟩, True.intro⟩, step114752⟩, True.intro⟩, step114753⟩, True.intro⟩, step114754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29151 : Forces 13 101 9 [1,4,0,7,0,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step61991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61992⟩, True.intro⟩, step61993⟩, True.intro⟩, step61994⟩, True.intro⟩, step61995⟩, True.intro⟩, step61996⟩, True.intro⟩
  decide +kernel

theorem step61997 : Forces 13 101 10 [1,4,0,7,0,0,8,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step61998 : Forces 13 101 10 [1,4,9,7,0,0,8,6,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114755 : Forces 13 101 11 [1,4,0,7,9,0,8,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114756 : Forces 13 101 11 [1,4,10,7,9,0,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114757 : Forces 13 101 11 [1,4,0,7,9,10,8,6,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step114758 : Forces 13 101 11 [1,4,0,7,9,0,8,6,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step182776 : Forces 13 101 12 [1,4,0,7,9,0,8,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step182777 : Forces 13 101 12 [1,4,11,7,9,0,8,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step449441 : Forces 13 101 18 [1,4,0,7,9,11,8,6,0,2,10,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449442 : Forces 13 101 18 [1,4,17,7,9,11,8,6,0,2,10,3] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step449443 : Forces 13 101 18 [1,4,0,7,9,11,8,6,17,2,10,3] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step445264 : Forces 13 101 17 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step449441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434315 : Forces 13 101 16 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine advance 3 5 ?_ step445264
  decide +kernel

theorem step409085 : Forces 13 101 15 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434315
  decide +kernel

theorem step359066 : Forces 13 101 14 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409085
  decide +kernel

theorem step270528 : Forces 13 101 13 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359066
  decide +kernel

theorem step182778 : Forces 13 101 12 [1,4,0,7,9,11,8,6,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270528
  decide +kernel

theorem step182779 : Forces 13 101 12 [1,4,0,7,9,0,8,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114759 : Forces 13 101 11 [1,4,0,7,9,0,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182777⟩, True.intro⟩, True.intro⟩, step182778⟩, True.intro⟩, True.intro⟩, step182779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61999 : Forces 13 101 10 [1,4,0,7,9,0,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114756⟩, True.intro⟩, True.intro⟩, step114757⟩, True.intro⟩, True.intro⟩, step114758⟩, True.intro⟩, step114759⟩, True.intro⟩
  decide +kernel

theorem step114760 : Forces 13 101 11 [1,4,0,7,0,9,8,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114761 : Forces 13 101 11 [1,4,10,7,0,9,8,6,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114762 : Forces 13 101 11 [1,4,0,7,10,9,8,6,0,2,0,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step114763 : Forces 13 101 11 [1,4,0,7,0,9,8,6,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step182780 : Forces 13 101 12 [1,4,0,7,0,9,8,6,0,2,10,3] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step182781 : Forces 13 101 12 [1,4,11,7,0,9,8,6,0,2,10,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step445265 : Forces 13 101 17 [1,4,0,7,11,9,8,6,0,2,10,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445266 : Forces 13 101 17 [1,4,16,7,11,9,8,6,0,2,10,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step445267 : Forces 13 101 17 [1,4,0,7,11,9,8,6,16,2,10,3] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step434316 : Forces 13 101 16 [1,4,0,7,11,9,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step445265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409086 : Forces 13 101 15 [1,4,0,7,11,9,8,6,0,2,10,3] [] Required := by
  refine advance 9 12 ?_ step434316
  decide +kernel

theorem step359067 : Forces 13 101 14 [1,4,0,7,11,9,8,6,0,2,10,3] [] Required := by
  refine advance 6 8 ?_ step409086
  decide +kernel

theorem step270529 : Forces 13 101 13 [1,4,0,7,11,9,8,6,0,2,10,3] [] Required := by
  refine advance 10 12 ?_ step359067
  decide +kernel

theorem step182782 : Forces 13 101 12 [1,4,0,7,11,9,8,6,0,2,10,3] [] Required := by
  refine advance 9 11 ?_ step270529
  decide +kernel

theorem step182783 : Forces 13 101 12 [1,4,0,7,0,9,8,6,11,2,10,3] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step114764 : Forces 13 101 11 [1,4,0,7,0,9,8,6,0,2,10,3] [] Required := by
  refine splitGap ?_ step182780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182781⟩, True.intro⟩, step182782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62000 : Forces 13 101 10 [1,4,0,7,0,9,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114761⟩, True.intro⟩, step114762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114763⟩, True.intro⟩, step114764⟩, True.intro⟩
  decide +kernel

theorem step62001 : Forces 13 101 10 [1,4,0,7,0,0,8,6,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step62002 : Forces 13 101 10 [1,4,0,7,0,0,8,6,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29152 : Forces 13 101 9 [1,4,0,7,0,0,8,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step61997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61998⟩, True.intro⟩, step61999⟩, step62000⟩, True.intro⟩, True.intro⟩, step62001⟩, True.intro⟩, step62002⟩, True.intro⟩
  decide +kernel

theorem step29153 : Forces 13 101 9 [1,4,0,7,0,0,0,6,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step62003 : Forces 13 101 10 [1,4,0,7,0,0,0,6,0,2,8,3] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step62004 : Forces 13 101 10 [1,4,9,7,0,0,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step62005 : Forces 13 101 10 [1,4,0,7,9,0,0,6,0,2,8,3] [] Required := by
  refine priced 10001 [(741,p 0xc98941544831439882c518828c2),(370,p 0xc96941144731431882c518828c2),(1482,p 0x1e318c),(370,p 0x318c)] ?_
  decide +kernel

theorem step62006 : Forces 13 101 10 [1,4,0,7,0,9,0,6,0,2,8,3] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step270530 : Forces 13 101 13 [1,4,0,7,0,0,9,6,0,2,8,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step270531 : Forces 13 101 13 [1,4,12,7,0,0,9,6,0,2,8,3] [] Required := by
  refine priced 2 [(1,p 0x4c94a07962948)] ?_
  decide +kernel

theorem step409087 : Forces 13 101 15 [1,4,0,7,12,0,9,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step409088 : Forces 13 101 15 [1,4,14,7,12,0,9,6,0,2,8,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step445268 : Forces 13 101 17 [1,4,0,7,12,14,9,6,0,2,8,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445269 : Forces 13 101 17 [1,4,16,7,12,14,9,6,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step445270 : Forces 13 101 17 [1,4,0,7,12,14,9,6,16,2,8,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step434317 : Forces 13 101 16 [1,4,0,7,12,14,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step445268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step409089 : Forces 13 101 15 [1,4,0,7,12,14,9,6,0,2,8,3] [] Required := by
  refine advance 6 8 ?_ step434317
  decide +kernel

theorem step409090 : Forces 13 101 15 [1,4,0,7,12,0,9,6,14,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step359068 : Forces 13 101 14 [1,4,0,7,12,0,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409088⟩, True.intro⟩, True.intro⟩, step409089⟩, True.intro⟩, True.intro⟩, step409090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270532 : Forces 13 101 13 [1,4,0,7,12,0,9,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359068
  decide +kernel

theorem step409091 : Forces 13 101 15 [1,4,0,7,0,12,9,6,0,2,8,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409092 : Forces 13 101 15 [1,4,14,7,0,12,9,6,0,2,8,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step409093 : Forces 13 101 15 [1,4,0,7,14,12,9,6,0,2,8,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step409094 : Forces 13 101 15 [1,4,0,7,0,12,9,6,14,2,8,3] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step359069 : Forces 13 101 14 [1,4,0,7,0,12,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step409091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409092⟩, True.intro⟩, step409093⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step270533 : Forces 13 101 13 [1,4,0,7,0,12,9,6,0,2,8,3] [] Required := by
  refine advance 9 12 ?_ step359069
  decide +kernel

theorem step270534 : Forces 13 101 13 [1,4,0,7,0,0,9,6,12,2,8,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step182784 : Forces 13 101 12 [1,4,0,7,0,0,9,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step270530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step270531⟩, True.intro⟩, step270532⟩, step270533⟩, True.intro⟩, True.intro⟩, step270534⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114765 : Forces 13 101 11 [1,4,0,7,0,0,9,6,0,2,8,3] [] Required := by
  refine advance 10 12 ?_ step182784
  decide +kernel

theorem step62007 : Forces 13 101 10 [1,4,0,7,0,0,9,6,0,2,8,3] [] Required := by
  refine advance 9 11 ?_ step114765
  decide +kernel

theorem step62008 : Forces 13 101 10 [1,4,0,7,0,0,0,6,9,2,8,3] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step29154 : Forces 13 101 9 [1,4,0,7,0,0,0,6,0,2,8,3] [] Required := by
  refine splitGap ?_ step62003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62004⟩, True.intro⟩, step62005⟩, step62006⟩, step62007⟩, True.intro⟩, step62008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13371 : Forces 13 101 8 [1,4,0,7,0,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step29148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29149⟩, True.intro⟩, step29150⟩, step29151⟩, step29152⟩, True.intro⟩, step29153⟩, True.intro⟩, step29154⟩, True.intro⟩
  decide +kernel

end Pure13L101

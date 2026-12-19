import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step29127 : Forces 13 101 9 [1,4,0,0,0,7,6,0,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step29128 : Forces 13 101 9 [1,4,8,0,0,7,6,0,0,2,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step61943 : Forces 13 101 10 [1,4,0,8,0,7,6,0,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step61944 : Forces 13 101 10 [1,4,9,8,0,7,6,0,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step114675 : Forces 13 101 11 [1,4,0,8,9,7,6,0,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step114676 : Forces 13 101 11 [1,4,10,8,9,7,6,0,0,2,0,3] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step114677 : Forces 13 101 11 [1,4,0,8,9,7,6,10,0,2,0,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step114678 : Forces 13 101 11 [1,4,0,8,9,7,6,0,10,2,0,3] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step114679 : Forces 13 101 11 [1,4,0,8,9,7,6,0,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61945 : Forces 13 101 10 [1,4,0,8,9,7,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step114675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114677⟩, step114678⟩, True.intro⟩, step114679⟩, True.intro⟩
  decide +kernel

theorem step114680 : Forces 13 101 11 [1,4,0,8,0,7,6,9,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114681 : Forces 13 101 11 [1,4,10,8,0,7,6,9,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step114682 : Forces 13 101 11 [1,4,0,8,10,7,6,9,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step114683 : Forces 13 101 11 [1,4,0,8,0,7,6,9,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114684 : Forces 13 101 11 [1,4,0,8,0,7,6,9,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61946 : Forces 13 101 10 [1,4,0,8,0,7,6,9,0,2,0,3] [] Required := by
  refine splitGap ?_ step114680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114681⟩, True.intro⟩, step114682⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114683⟩, True.intro⟩, step114684⟩, True.intro⟩
  decide +kernel

theorem step61947 : Forces 13 101 10 [1,4,0,8,0,7,6,0,9,2,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d431692a520e21061e394824418820c2),(834,p 0x3262d43169264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step114685 : Forces 13 101 11 [1,4,0,8,0,7,6,0,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step114686 : Forces 13 101 11 [1,4,10,8,0,7,6,0,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114687 : Forces 13 101 11 [1,4,0,8,10,7,6,0,0,2,9,3] [] Required := by
  refine priced 10001 [(1667,p 0xaa2420e24318818c2),(3333,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step434300 : Forces 13 101 16 [1,4,0,8,0,7,6,10,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434301 : Forces 13 101 16 [1,4,15,8,0,7,6,10,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434302 : Forces 13 101 16 [1,4,0,8,15,7,6,10,0,2,9,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step434303 : Forces 13 101 16 [1,4,0,8,0,7,6,10,15,2,9,3] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step409080 : Forces 13 101 15 [1,4,0,8,0,7,6,10,0,2,9,3] [] Required := by
  refine splitGap ?_ step434300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434301⟩, True.intro⟩, step434302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359052 : Forces 13 101 14 [1,4,0,8,0,7,6,10,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409080
  decide +kernel

theorem step270523 : Forces 13 101 13 [1,4,0,8,0,7,6,10,0,2,9,3] [] Required := by
  refine advance 5 7 ?_ step359052
  decide +kernel

theorem step182759 : Forces 13 101 12 [1,4,0,8,0,7,6,10,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270523
  decide +kernel

theorem step114688 : Forces 13 101 11 [1,4,0,8,0,7,6,10,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182759
  decide +kernel

theorem step114689 : Forces 13 101 11 [1,4,0,8,0,7,6,0,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61948 : Forces 13 101 10 [1,4,0,8,0,7,6,0,0,2,9,3] [] Required := by
  refine splitGap ?_ step114685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114686⟩, True.intro⟩, step114687⟩, True.intro⟩, True.intro⟩, step114688⟩, step114689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29129 : Forces 13 101 9 [1,4,0,8,0,7,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step61943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61944⟩, True.intro⟩, step61945⟩, True.intro⟩, True.intro⟩, step61946⟩, step61947⟩, True.intro⟩, step61948⟩, True.intro⟩
  decide +kernel

theorem step29130 : Forces 13 101 9 [1,4,0,0,8,7,6,0,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e210610828f2c418820c2),(1,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step61949 : Forces 13 101 10 [1,4,0,0,0,7,6,8,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step61950 : Forces 13 101 10 [1,4,9,0,0,7,6,8,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step114690 : Forces 13 101 11 [1,4,0,9,0,7,6,8,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114691 : Forces 13 101 11 [1,4,10,9,0,7,6,8,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step114692 : Forces 13 101 11 [1,4,0,9,10,7,6,8,0,2,0,3] [] Required := by
  refine priced 16 [(1,p 0x64c5a8c98940a49c524c34518828c2),(2,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step114693 : Forces 13 101 11 [1,4,0,9,0,7,6,8,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114694 : Forces 13 101 11 [1,4,0,9,0,7,6,8,0,2,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step61951 : Forces 13 101 10 [1,4,0,9,0,7,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step114690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114691⟩, True.intro⟩, step114692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114693⟩, True.intro⟩, step114694⟩, True.intro⟩
  decide +kernel

theorem step61952 : Forces 13 101 10 [1,4,0,0,9,7,6,8,0,2,0,3] [] Required := by
  refine priced 10004 [(192,p 0x3262d464c4a0624e2d261492913c718838c2),(193,p 0x3262d464c4a05a4e29261492913c618830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61953 : Forces 13 101 10 [1,4,0,0,0,7,6,8,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step61954 : Forces 13 101 10 [1,4,0,0,0,7,6,8,0,2,9,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step29131 : Forces 13 101 9 [1,4,0,0,0,7,6,8,0,2,0,3] [] Required := by
  refine splitGap ?_ step61949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61950⟩, step61951⟩, step61952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61953⟩, True.intro⟩, step61954⟩, True.intro⟩
  decide +kernel

theorem step29132 : Forces 13 101 9 [1,4,0,0,0,7,6,0,8,2,0,3] [] Required := by
  refine priced 10002 [(455,p 0x64c5a862d254a41c420c3cf2c418820c2),(454,p 0x64c5a862d254a41c420c3cf24418820c2),(455,p 0x64c5a862d254a41c420c3cd24418820c2),(454,p 0x64c5a842103491c318818c2)] ?_
  decide +kernel

theorem step29133 : Forces 13 101 9 [1,4,0,0,0,7,6,0,0,2,8,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step13365 : Forces 13 101 8 [1,4,0,0,0,7,6,0,0,2,0,3] [] Required := by
  refine splitGap ?_ step29127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29128⟩, step29129⟩, step29130⟩, True.intro⟩, True.intro⟩, step29131⟩, step29132⟩, True.intro⟩, step29133⟩, True.intro⟩
  decide +kernel

theorem step29134 : Forces 13 101 9 [1,4,0,0,0,0,6,7,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step29135 : Forces 13 101 9 [1,4,8,0,0,0,6,7,0,2,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step61955 : Forces 13 101 10 [1,4,0,8,0,0,6,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step61956 : Forces 13 101 10 [1,4,9,8,0,0,6,7,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114695 : Forces 13 101 11 [1,4,0,8,9,0,6,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114696 : Forces 13 101 11 [1,4,10,8,9,0,6,7,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x19316a3262502d272a498a20c41061863083182),(104,p 0x19316a3262502d272a498a1cc40e61863083182),(48,p 0x19316a3262502d272a418a1cc40e61863083182),(19,p 0x64c5a8c98940b49c89062873103986),(200,p 0x64c5a8c98940b49c89062863103186),(200,p 0x64c5a8c98940a49c89062863103186),(19,p 0x64c5a8c96940a49c89062863103186),(19,p 0x19316a325a504473143188),(57,p 0xc98b5192d2822398a),(38,p 0xc98b519292822398a),(19,p 0xc98b515292822318a),(915,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step114697 : Forces 13 101 11 [1,4,0,8,9,10,6,7,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step114698 : Forces 13 101 11 [1,4,0,8,9,0,6,7,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step114699 : Forces 13 101 11 [1,4,0,8,9,0,6,7,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step61957 : Forces 13 101 10 [1,4,0,8,9,0,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114696⟩, True.intro⟩, True.intro⟩, step114697⟩, True.intro⟩, True.intro⟩, step114698⟩, True.intro⟩, step114699⟩, True.intro⟩
  decide +kernel

theorem step114700 : Forces 13 101 11 [1,4,0,8,0,9,6,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114701 : Forces 13 101 11 [1,4,10,8,0,9,6,7,0,2,0,3] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step182760 : Forces 13 101 12 [1,4,0,8,10,9,6,7,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182761 : Forces 13 101 12 [1,4,11,8,10,9,6,7,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step182762 : Forces 13 101 12 [1,4,0,8,10,9,6,7,11,2,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step182763 : Forces 13 101 12 [1,4,0,8,10,9,6,7,0,2,11,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step114702 : Forces 13 101 11 [1,4,0,8,10,9,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step182760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182761⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182762⟩, True.intro⟩, step182763⟩, True.intro⟩
  decide +kernel

theorem step114703 : Forces 13 101 11 [1,4,0,8,0,9,6,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114704 : Forces 13 101 11 [1,4,0,8,0,9,6,7,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step61958 : Forces 13 101 10 [1,4,0,8,0,9,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114701⟩, True.intro⟩, step114702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114703⟩, True.intro⟩, step114704⟩, True.intro⟩
  decide +kernel

theorem step61959 : Forces 13 101 10 [1,4,0,8,0,0,6,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step114705 : Forces 13 101 11 [1,4,0,8,0,0,6,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step114706 : Forces 13 101 11 [1,4,10,8,0,0,6,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114707 : Forces 13 101 11 [1,4,0,8,10,0,6,7,0,2,9,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step434304 : Forces 13 101 16 [1,4,0,8,0,10,6,7,0,2,9,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step434305 : Forces 13 101 16 [1,4,15,8,0,10,6,7,0,2,9,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step434306 : Forces 13 101 16 [1,4,0,8,15,10,6,7,0,2,9,3] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step434307 : Forces 13 101 16 [1,4,0,8,0,10,6,7,15,2,9,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step409081 : Forces 13 101 15 [1,4,0,8,0,10,6,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step434304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434305⟩, True.intro⟩, step434306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359053 : Forces 13 101 14 [1,4,0,8,0,10,6,7,0,2,9,3] [] Required := by
  refine advance 9 12 ?_ step409081
  decide +kernel

theorem step270524 : Forces 13 101 13 [1,4,0,8,0,10,6,7,0,2,9,3] [] Required := by
  refine advance 6 8 ?_ step359053
  decide +kernel

theorem step182764 : Forces 13 101 12 [1,4,0,8,0,10,6,7,0,2,9,3] [] Required := by
  refine advance 10 12 ?_ step270524
  decide +kernel

theorem step114708 : Forces 13 101 11 [1,4,0,8,0,10,6,7,0,2,9,3] [] Required := by
  refine advance 9 11 ?_ step182764
  decide +kernel

theorem step114709 : Forces 13 101 11 [1,4,0,8,0,0,6,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61960 : Forces 13 101 10 [1,4,0,8,0,0,6,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114706⟩, True.intro⟩, step114707⟩, step114708⟩, True.intro⟩, True.intro⟩, step114709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29136 : Forces 13 101 9 [1,4,0,8,0,0,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61956⟩, True.intro⟩, step61957⟩, step61958⟩, True.intro⟩, True.intro⟩, step61959⟩, True.intro⟩, step61960⟩, True.intro⟩
  decide +kernel

theorem step61961 : Forces 13 101 10 [1,4,0,0,8,0,6,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step61962 : Forces 13 101 10 [1,4,9,0,8,0,6,7,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114710 : Forces 13 101 11 [1,4,0,9,8,0,6,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step114711 : Forces 13 101 11 [1,4,10,9,8,0,6,7,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x3262d464c4a0524e4483143988),(588,p 0x19316a2e52504473143188),(589,p 0x3262d429291e318a)] ?_
  decide +kernel

theorem step114712 : Forces 13 101 11 [1,4,0,9,8,10,6,7,0,2,0,3] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e2c518828c2)] ?_
  decide +kernel

theorem step114713 : Forces 13 101 11 [1,4,0,9,8,0,6,7,10,2,0,3] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step114714 : Forces 13 101 11 [1,4,0,9,8,0,6,7,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step61963 : Forces 13 101 10 [1,4,0,9,8,0,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114711⟩, True.intro⟩, True.intro⟩, step114712⟩, True.intro⟩, True.intro⟩, step114713⟩, True.intro⟩, step114714⟩, True.intro⟩
  decide +kernel

theorem step61964 : Forces 13 101 10 [1,4,0,0,8,9,6,7,0,2,0,3] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(1363,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61965 : Forces 13 101 10 [1,4,0,0,8,0,6,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step114715 : Forces 13 101 11 [1,4,0,0,8,0,6,7,0,2,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step114716 : Forces 13 101 11 [1,4,10,0,8,0,6,7,0,2,9,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step114717 : Forces 13 101 11 [1,4,0,10,8,0,6,7,0,2,9,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a05a4e44831439882c518828c2),(2,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step114718 : Forces 13 101 11 [1,4,0,0,8,10,6,7,0,2,9,3] [] Required := by
  refine priced 4 [(1,p 0x14948b1c318818c2),(1,p 0x29291618c6)] ?_
  decide +kernel

theorem step114719 : Forces 13 101 11 [1,4,0,0,8,0,6,7,10,2,9,3] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step61966 : Forces 13 101 10 [1,4,0,0,8,0,6,7,0,2,9,3] [] Required := by
  refine splitGap ?_ step114715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114716⟩, step114717⟩, True.intro⟩, step114718⟩, True.intro⟩, True.intro⟩, step114719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29137 : Forces 13 101 9 [1,4,0,0,8,0,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61962⟩, step61963⟩, True.intro⟩, step61964⟩, True.intro⟩, True.intro⟩, step61965⟩, True.intro⟩, step61966⟩, True.intro⟩
  decide +kernel

theorem step61967 : Forces 13 101 10 [1,4,0,0,0,8,6,7,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step61968 : Forces 13 101 10 [1,4,9,0,0,8,6,7,0,2,0,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step114720 : Forces 13 101 11 [1,4,0,9,0,8,6,7,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step114721 : Forces 13 101 11 [1,4,10,9,0,8,6,7,0,2,0,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step182765 : Forces 13 101 12 [1,4,0,9,10,8,6,7,0,2,0,3] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step182766 : Forces 13 101 12 [1,4,11,9,10,8,6,7,0,2,0,3] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step182767 : Forces 13 101 12 [1,4,0,9,10,8,6,7,11,2,0,3] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step182768 : Forces 13 101 12 [1,4,0,9,10,8,6,7,0,2,11,3] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step114722 : Forces 13 101 11 [1,4,0,9,10,8,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step182765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182767⟩, True.intro⟩, step182768⟩, True.intro⟩
  decide +kernel

theorem step114723 : Forces 13 101 11 [1,4,0,9,0,8,6,7,10,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step114724 : Forces 13 101 11 [1,4,0,9,0,8,6,7,0,2,10,3] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step61969 : Forces 13 101 10 [1,4,0,9,0,8,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step114720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114721⟩, True.intro⟩, step114722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114723⟩, True.intro⟩, step114724⟩, True.intro⟩
  decide +kernel

theorem step61970 : Forces 13 101 10 [1,4,0,0,9,8,6,7,0,2,0,3] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e29261492913c618830c2),(1363,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step61971 : Forces 13 101 10 [1,4,0,0,0,8,6,7,9,2,0,3] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step61972 : Forces 13 101 10 [1,4,0,0,0,8,6,7,0,2,9,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step29138 : Forces 13 101 9 [1,4,0,0,0,8,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step61967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61968⟩, step61969⟩, step61970⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61971⟩, True.intro⟩, step61972⟩, True.intro⟩
  decide +kernel

theorem step29139 : Forces 13 101 9 [1,4,0,0,0,0,6,7,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step29140 : Forces 13 101 9 [1,4,0,0,0,0,6,7,0,2,8,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step13366 : Forces 13 101 8 [1,4,0,0,0,0,6,7,0,2,0,3] [] Required := by
  refine splitGap ?_ step29134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29135⟩, step29136⟩, step29137⟩, step29138⟩, True.intro⟩, True.intro⟩, step29139⟩, True.intro⟩, step29140⟩, True.intro⟩
  decide +kernel

theorem step13367 : Forces 13 101 8 [1,4,0,0,0,0,6,0,7,2,0,3] [] Required := by
  refine priced 10000 [(122,p 0xc98b50c5a4c94839544f34518828c2),(858,p 0xc98b50c5a4a9483913cf2c418820c2),(142,p 0xc98b50c5a4a94838f3cb2c418820c2),(368,p 0xc98b50c5a4a90838f3cb1c318818c2),(204,p 0x19316a10840f3491c318818c2),(61,p 0x529418c6)] ?_
  decide +kernel

theorem step13368 : Forces 13 101 8 [1,4,0,0,0,0,6,0,0,2,7,3] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838f2cb1c318818c2),(3334,p 0x4c84206962108)] ?_
  decide +kernel

theorem step13369 : Forces 13 101 8 [1,4,0,0,0,0,0,6,0,2,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step29141 : Forces 13 101 9 [1,4,7,0,0,0,0,6,0,2,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step29142 : Forces 13 101 9 [1,4,7,8,0,0,0,6,0,2,0,3] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step61973 : Forces 13 101 10 [1,4,7,0,8,0,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step61974 : Forces 13 101 10 [1,4,7,9,8,0,0,6,0,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step114725 : Forces 13 101 11 [1,4,7,0,8,9,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114726 : Forces 13 101 11 [1,4,7,10,8,9,0,6,0,2,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step114727 : Forces 13 101 11 [1,4,7,0,8,9,10,6,0,2,0,3] [] Required := by
  refine priced 8 [(1,p 0x3262d454a4a058841842082102),(1,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step114728 : Forces 13 101 11 [1,4,7,0,8,9,0,6,10,2,0,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step114729 : Forces 13 101 11 [1,4,7,0,8,9,0,6,0,2,10,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step61975 : Forces 13 101 10 [1,4,7,0,8,9,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114726⟩, True.intro⟩, True.intro⟩, step114727⟩, True.intro⟩, step114728⟩, True.intro⟩, step114729⟩, True.intro⟩
  decide +kernel

theorem step61976 : Forces 13 101 10 [1,4,7,0,8,0,9,6,0,2,0,3] [] Required := by
  refine priced 10 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x64c5a852523c63142108)] ?_
  decide +kernel

theorem step61977 : Forces 13 101 10 [1,4,7,0,8,0,0,6,9,2,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61978 : Forces 13 101 10 [1,4,7,0,8,0,0,6,0,2,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step29143 : Forces 13 101 9 [1,4,7,0,8,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step61973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61974⟩, True.intro⟩, step61975⟩, step61976⟩, True.intro⟩, step61977⟩, True.intro⟩, step61978⟩, True.intro⟩
  decide +kernel

theorem step61979 : Forces 13 101 10 [1,4,7,0,0,8,0,6,0,2,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step61980 : Forces 13 101 10 [1,4,7,9,0,8,0,6,0,2,0,3] [] Required := by
  refine priced 10000 [(588,p 0x19316a32625054839888e520528c2944),(588,p 0x64c5a8b94941120e61e3148),(589,p 0x19316a1494911ce61a2948)] ?_
  decide +kernel

theorem step114730 : Forces 13 101 11 [1,4,7,0,9,8,0,6,0,2,0,3] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step114731 : Forces 13 101 11 [1,4,7,10,9,8,0,6,0,2,0,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step114732 : Forces 13 101 11 [1,4,7,0,9,8,10,6,0,2,0,3] [] Required := by
  refine priced 8 [(1,p 0x3262d454a4a058841842082102),(1,p 0xc98b5152928162106)] ?_
  decide +kernel

theorem step114733 : Forces 13 101 11 [1,4,7,0,9,8,0,6,10,2,0,3] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step114734 : Forces 13 101 11 [1,4,7,0,9,8,0,6,0,2,10,3] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step61981 : Forces 13 101 10 [1,4,7,0,9,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step114730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114731⟩, True.intro⟩, True.intro⟩, step114732⟩, True.intro⟩, step114733⟩, True.intro⟩, step114734⟩, True.intro⟩
  decide +kernel

theorem step61982 : Forces 13 101 10 [1,4,7,0,0,8,9,6,0,2,0,3] [] Required := by
  refine priced 10001 [(1667,p 0xc98b51529281e58841842082102),(833,p 0x3262d454a4a07922106)] ?_
  decide +kernel

theorem step61983 : Forces 13 101 10 [1,4,7,0,0,8,0,6,9,2,0,3] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step61984 : Forces 13 101 10 [1,4,7,0,0,8,0,6,0,2,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step29144 : Forces 13 101 9 [1,4,7,0,0,8,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step61979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step61980⟩, step61981⟩, True.intro⟩, step61982⟩, True.intro⟩, step61983⟩, True.intro⟩, step61984⟩, True.intro⟩
  decide +kernel

theorem step29145 : Forces 13 101 9 [1,4,7,0,0,0,8,6,0,2,0,3] [] Required := by
  refine priced 10001 [(476,p 0x64c5a8c96940a49c8a268a41852082902),(953,p 0x3262d454a4a089e58841842082102),(238,p 0xc98b5152928226922106),(476,p 0xc98b50a4a47962108)] ?_
  decide +kernel

theorem step29146 : Forces 13 101 9 [1,4,7,0,0,0,0,6,8,2,0,3] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a278a41852082902),(1,p 0x3262d431692689e68841842082102),(1,p 0x19316a2279a2908)] ?_
  decide +kernel

theorem step29147 : Forces 13 101 9 [1,4,7,0,0,0,0,6,0,2,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step13370 : Forces 13 101 8 [1,4,7,0,0,0,0,6,0,2,0,3] [] Required := by
  refine splitGap ?_ step29141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29142⟩, step29143⟩, step29144⟩, step29145⟩, True.intro⟩, step29146⟩, True.intro⟩, step29147⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40852 : Forces 13 101 9 [1,4,0,0,7,0,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84900 : Forces 13 101 10 [1,4,8,0,7,0,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step84901 : Forces 13 101 10 [1,4,8,9,7,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step146074 : Forces 13 101 11 [1,4,8,0,7,9,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4659250712830841478a41852082902),(1,p 0x19316a32992838841868841842082102),(1,p 0xc98b5134c841c2908)] ?_
  decide +kernel

theorem step146075 : Forces 13 101 11 [1,4,8,10,7,9,6,0,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step146076 : Forces 13 101 11 [1,4,8,0,7,9,6,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146077 : Forces 13 101 11 [1,4,8,0,7,9,6,0,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146078 : Forces 13 101 11 [1,4,8,0,7,9,6,0,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84902 : Forces 13 101 10 [1,4,8,0,7,9,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146076⟩, step146077⟩, True.intro⟩, step146078⟩, True.intro⟩
  decide +kernel

theorem step146079 : Forces 13 101 11 [1,4,8,0,7,0,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146080 : Forces 13 101 11 [1,4,8,10,7,0,6,9,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step224747 : Forces 13 101 12 [1,4,8,0,7,10,6,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step224748 : Forces 13 101 12 [1,4,8,11,7,10,6,9,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step224749 : Forces 13 101 12 [1,4,8,0,7,10,6,9,11,3,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step224750 : Forces 13 101 12 [1,4,8,0,7,10,6,9,0,3,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step146081 : Forces 13 101 11 [1,4,8,0,7,10,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step224748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224749⟩, True.intro⟩, step224750⟩, True.intro⟩
  decide +kernel

theorem step146082 : Forces 13 101 11 [1,4,8,0,7,0,6,9,10,3,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step146083 : Forces 13 101 11 [1,4,8,0,7,0,6,9,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step84903 : Forces 13 101 10 [1,4,8,0,7,0,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146080⟩, True.intro⟩, step146081⟩, True.intro⟩, True.intro⟩, step146082⟩, True.intro⟩, step146083⟩, True.intro⟩
  decide +kernel

theorem step84904 : Forces 13 101 10 [1,4,8,0,7,0,6,0,9,3,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step84905 : Forces 13 101 10 [1,4,8,0,7,0,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step40853 : Forces 13 101 9 [1,4,8,0,7,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84901⟩, True.intro⟩, step84902⟩, True.intro⟩, step84903⟩, step84904⟩, True.intro⟩, step84905⟩, True.intro⟩
  decide +kernel

theorem step84906 : Forces 13 101 10 [1,4,0,8,7,0,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84907 : Forces 13 101 10 [1,4,9,8,7,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d072a498a20c41061863083182),(104,p 0x3262d46592d072a498a1cc40e61863083182),(48,p 0x3262d46592d072a418a1cc40e61863083182),(19,p 0xc98b51964b41c89062873103986),(200,p 0xc98b51964b41c89062863103186),(200,p 0xc98b51964a41c89062863103186),(19,p 0xc98b5195ca41c89062863103186),(19,p 0x64c5a8cae420e4473143188),(57,p 0x3262d4657210722398a),(38,p 0x3262d4655210722398a),(19,p 0x3262d4555210722318a),(915,p 0x3262d455121071e318a)] ?_
  decide +kernel

theorem step84908 : Forces 13 101 10 [1,4,0,8,7,9,6,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step84909 : Forces 13 101 10 [1,4,0,8,7,0,6,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84910 : Forces 13 101 10 [1,4,0,8,7,0,6,0,9,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step146084 : Forces 13 101 11 [1,4,0,8,7,0,6,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step146085 : Forces 13 101 11 [1,4,10,8,7,0,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step146086 : Forces 13 101 11 [1,4,0,8,7,10,6,0,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1544841c18c6)] ?_
  decide +kernel

theorem step387150 : Forces 13 101 14 [1,4,0,8,7,0,6,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387151 : Forces 13 101 14 [1,4,13,8,7,0,6,10,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step450224 : Forces 13 101 18 [1,4,0,8,7,13,6,10,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450225 : Forces 13 101 18 [1,4,17,8,7,13,6,10,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step450226 : Forces 13 101 18 [1,4,0,8,7,13,6,10,17,3,9,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step448130 : Forces 13 101 17 [1,4,0,8,7,13,6,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step450224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441033 : Forces 13 101 16 [1,4,0,8,7,13,6,10,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448130
  decide +kernel

theorem step423887 : Forces 13 101 15 [1,4,0,8,7,13,6,10,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441033
  decide +kernel

theorem step387152 : Forces 13 101 14 [1,4,0,8,7,13,6,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423887
  decide +kernel

theorem step387153 : Forces 13 101 14 [1,4,0,8,7,0,6,10,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318120 : Forces 13 101 13 [1,4,0,8,7,0,6,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step387150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387151⟩, True.intro⟩, True.intro⟩, step387152⟩, True.intro⟩, True.intro⟩, step387153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224751 : Forces 13 101 12 [1,4,0,8,7,0,6,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318120
  decide +kernel

theorem step146087 : Forces 13 101 11 [1,4,0,8,7,0,6,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224751
  decide +kernel

theorem step146088 : Forces 13 101 11 [1,4,0,8,7,0,6,0,10,3,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e3c731431882c418820c2),(2857,p 0x8420318c)] ?_
  decide +kernel

theorem step84911 : Forces 13 101 10 [1,4,0,8,7,0,6,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146085⟩, True.intro⟩, True.intro⟩, step146086⟩, True.intro⟩, step146087⟩, step146088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40854 : Forces 13 101 9 [1,4,0,8,7,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84907⟩, True.intro⟩, True.intro⟩, step84908⟩, True.intro⟩, step84909⟩, step84910⟩, True.intro⟩, step84911⟩, True.intro⟩
  decide +kernel

theorem step84912 : Forces 13 101 10 [1,4,0,0,7,8,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84913 : Forces 13 101 10 [1,4,9,0,7,8,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step146089 : Forces 13 101 11 [1,4,0,9,7,8,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146090 : Forces 13 101 11 [1,4,10,9,7,8,6,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step146091 : Forces 13 101 11 [1,4,0,9,7,8,6,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step146092 : Forces 13 101 11 [1,4,0,9,7,8,6,0,10,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146093 : Forces 13 101 11 [1,4,0,9,7,8,6,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84914 : Forces 13 101 10 [1,4,0,9,7,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146091⟩, step146092⟩, True.intro⟩, step146093⟩, True.intro⟩
  decide +kernel

theorem step84915 : Forces 13 101 10 [1,4,0,0,7,8,6,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146094 : Forces 13 101 11 [1,4,0,0,7,8,6,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step146095 : Forces 13 101 11 [1,4,10,0,7,8,6,0,9,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step146096 : Forces 13 101 11 [1,4,0,10,7,8,6,0,9,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146097 : Forces 13 101 11 [1,4,0,0,7,8,6,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step146098 : Forces 13 101 11 [1,4,0,0,7,8,6,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84916 : Forces 13 101 10 [1,4,0,0,7,8,6,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step146094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146095⟩, step146096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146097⟩, True.intro⟩, True.intro⟩, step146098⟩, True.intro⟩
  decide +kernel

theorem step84917 : Forces 13 101 10 [1,4,0,0,7,8,6,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40855 : Forces 13 101 9 [1,4,0,0,7,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84913⟩, step84914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84915⟩, step84916⟩, True.intro⟩, step84917⟩, True.intro⟩
  decide +kernel

theorem step84918 : Forces 13 101 10 [1,4,0,0,7,0,6,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step84919 : Forces 13 101 10 [1,4,9,0,7,0,6,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146099 : Forces 13 101 11 [1,4,0,9,7,0,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146100 : Forces 13 101 11 [1,4,10,9,7,0,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step146101 : Forces 13 101 11 [1,4,0,9,7,10,6,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step146102 : Forces 13 101 11 [1,4,0,9,7,0,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224752 : Forces 13 101 12 [1,4,0,9,7,0,6,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224753 : Forces 13 101 12 [1,4,11,9,7,0,6,8,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450967 : Forces 13 101 20 [1,4,0,9,7,11,6,8,0,3,10,2] [19] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450968 : Forces 13 101 20 [1,4,19,9,7,11,6,8,0,3,10,2] [] Required := by
  refine collision 1 4 4 8 32 ?_
  decide +kernel

theorem step450969 : Forces 13 101 20 [1,4,0,9,7,11,6,8,19,3,10,2] [] Required := by
  refine collision 4 8 8 11 32 ?_
  decide +kernel

theorem step450787 : Forces 13 101 19 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step450967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450227 : Forces 13 101 18 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 4 6 ?_ step450787
  decide +kernel

theorem step448131 : Forces 13 101 17 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step450227
  decide +kernel

theorem step441034 : Forces 13 101 16 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step448131
  decide +kernel

theorem step423888 : Forces 13 101 15 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441034
  decide +kernel

theorem step387154 : Forces 13 101 14 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423888
  decide +kernel

theorem step318121 : Forces 13 101 13 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387154
  decide +kernel

theorem step224754 : Forces 13 101 12 [1,4,0,9,7,11,6,8,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318121
  decide +kernel

theorem step224755 : Forces 13 101 12 [1,4,0,9,7,0,6,8,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146103 : Forces 13 101 11 [1,4,0,9,7,0,6,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step224752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224753⟩, True.intro⟩, True.intro⟩, step224754⟩, True.intro⟩, True.intro⟩, step224755⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84920 : Forces 13 101 10 [1,4,0,9,7,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146100⟩, True.intro⟩, True.intro⟩, step146101⟩, True.intro⟩, True.intro⟩, step146102⟩, True.intro⟩, step146103⟩, True.intro⟩
  decide +kernel

theorem step146104 : Forces 13 101 11 [1,4,0,0,7,9,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146105 : Forces 13 101 11 [1,4,10,0,7,9,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224756 : Forces 13 101 12 [1,4,0,10,7,9,6,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224757 : Forces 13 101 12 [1,4,11,10,7,9,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step224758 : Forces 13 101 12 [1,4,0,10,7,9,6,8,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224759 : Forces 13 101 12 [1,4,0,10,7,9,6,8,0,3,11,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step146106 : Forces 13 101 11 [1,4,0,10,7,9,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224758⟩, True.intro⟩, step224759⟩, True.intro⟩
  decide +kernel

theorem step146107 : Forces 13 101 11 [1,4,0,0,7,9,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step146108 : Forces 13 101 11 [1,4,0,0,7,9,6,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84921 : Forces 13 101 10 [1,4,0,0,7,9,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146105⟩, step146106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146107⟩, True.intro⟩, step146108⟩, True.intro⟩
  decide +kernel

theorem step84922 : Forces 13 101 10 [1,4,0,0,7,0,6,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step84923 : Forces 13 101 10 [1,4,0,0,7,0,6,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40856 : Forces 13 101 9 [1,4,0,0,7,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84919⟩, step84920⟩, True.intro⟩, step84921⟩, True.intro⟩, True.intro⟩, step84922⟩, True.intro⟩, step84923⟩, True.intro⟩
  decide +kernel

theorem step84924 : Forces 13 101 10 [1,4,0,0,7,0,6,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step146109 : Forces 13 101 11 [1,4,9,0,7,0,6,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step146110 : Forces 13 101 11 [1,4,9,10,7,0,6,0,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step318122 : Forces 13 101 13 [1,4,9,0,7,10,6,0,8,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step318123 : Forces 13 101 13 [1,4,9,12,7,10,6,0,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a),(1,p 0x64c5a862d24c941c420c),(1,p 0x19316a26420e)] ?_
  decide +kernel

theorem step318124 : Forces 13 101 13 [1,4,9,0,7,10,6,12,8,3,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step318125 : Forces 13 101 13 [1,4,9,0,7,10,6,0,8,3,12,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step224760 : Forces 13 101 12 [1,4,9,0,7,10,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step318122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318124⟩, True.intro⟩, True.intro⟩, step318125⟩, True.intro⟩
  decide +kernel

theorem step146111 : Forces 13 101 11 [1,4,9,0,7,10,6,0,8,3,0,2] [] Required := by
  refine advance 8 10 ?_ step224760
  decide +kernel

theorem step146112 : Forces 13 101 11 [1,4,9,0,7,0,6,10,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146113 : Forces 13 101 11 [1,4,9,0,7,0,6,0,8,3,10,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step84925 : Forces 13 101 10 [1,4,9,0,7,0,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step146109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146110⟩, True.intro⟩, step146111⟩, True.intro⟩, step146112⟩, True.intro⟩, True.intro⟩, step146113⟩, True.intro⟩
  decide +kernel

theorem step84926 : Forces 13 101 10 [1,4,0,9,7,0,6,0,8,3,0,2] [] Required := by
  refine priced 9998 [(172,p 0x3262d4316932520e44731439882c518828c2),(1207,p 0x3262d431692a520e44731439882c418820c2),(345,p 0x64c5a8318c)] ?_
  decide +kernel

theorem step146114 : Forces 13 101 11 [1,4,0,0,7,9,6,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step146115 : Forces 13 101 11 [1,4,10,0,7,9,6,0,8,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step146116 : Forces 13 101 11 [1,4,0,10,7,9,6,0,8,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146117 : Forces 13 101 11 [1,4,0,0,7,9,6,10,8,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146118 : Forces 13 101 11 [1,4,0,0,7,9,6,0,8,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84927 : Forces 13 101 10 [1,4,0,0,7,9,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step146114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146115⟩, step146116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146117⟩, True.intro⟩, True.intro⟩, step146118⟩, True.intro⟩
  decide +kernel

theorem step84928 : Forces 13 101 10 [1,4,0,0,7,0,6,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step84929 : Forces 13 101 10 [1,4,0,0,7,0,6,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40857 : Forces 13 101 9 [1,4,0,0,7,0,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84925⟩, step84926⟩, True.intro⟩, step84927⟩, True.intro⟩, step84928⟩, True.intro⟩, True.intro⟩, step84929⟩, True.intro⟩
  decide +kernel

theorem step84930 : Forces 13 101 10 [1,4,0,0,7,0,6,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84931 : Forces 13 101 10 [1,4,9,0,7,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318126 : Forces 13 101 13 [1,4,0,9,7,0,6,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318127 : Forces 13 101 13 [1,4,12,9,7,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423889 : Forces 13 101 15 [1,4,0,9,7,12,6,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423890 : Forces 13 101 15 [1,4,14,9,7,12,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step441035 : Forces 13 101 16 [1,4,0,9,7,12,6,14,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441036 : Forces 13 101 16 [1,4,15,9,7,12,6,14,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441037 : Forces 13 101 16 [1,4,0,9,7,12,6,14,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423891 : Forces 13 101 15 [1,4,0,9,7,12,6,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step441035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441036⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423892 : Forces 13 101 15 [1,4,0,9,7,12,6,0,14,3,8,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step387155 : Forces 13 101 14 [1,4,0,9,7,12,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423891⟩, step423892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318128 : Forces 13 101 13 [1,4,0,9,7,12,6,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387155
  decide +kernel

theorem step423893 : Forces 13 101 15 [1,4,0,9,7,0,6,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423894 : Forces 13 101 15 [1,4,14,9,7,0,6,12,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441038 : Forces 13 101 16 [1,4,0,9,7,14,6,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441039 : Forces 13 101 16 [1,4,15,9,7,14,6,12,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step441040 : Forces 13 101 16 [1,4,0,9,7,14,6,12,15,3,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423895 : Forces 13 101 15 [1,4,0,9,7,14,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441041 : Forces 13 101 16 [1,4,0,9,7,0,6,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441042 : Forces 13 101 16 [1,4,15,9,7,0,6,12,14,3,8,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step441043 : Forces 13 101 16 [1,4,0,9,7,15,6,12,14,3,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step423896 : Forces 13 101 15 [1,4,0,9,7,0,6,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step441041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441042⟩, True.intro⟩, True.intro⟩, step441043⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387156 : Forces 13 101 14 [1,4,0,9,7,0,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423894⟩, True.intro⟩, True.intro⟩, step423895⟩, True.intro⟩, True.intro⟩, step423896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318129 : Forces 13 101 13 [1,4,0,9,7,0,6,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387156
  decide +kernel

theorem step318130 : Forces 13 101 13 [1,4,0,9,7,0,6,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step224761 : Forces 13 101 12 [1,4,0,9,7,0,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318127⟩, True.intro⟩, True.intro⟩, step318128⟩, True.intro⟩, step318129⟩, step318130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146119 : Forces 13 101 11 [1,4,0,9,7,0,6,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224761
  decide +kernel

theorem step84932 : Forces 13 101 10 [1,4,0,9,7,0,6,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146119
  decide +kernel

theorem step84933 : Forces 13 101 10 [1,4,0,0,7,9,6,0,0,3,8,2] [] Required := by
  refine priced 5 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step318131 : Forces 13 101 13 [1,4,0,0,7,0,6,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step318132 : Forces 13 101 13 [1,4,12,0,7,0,6,9,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182108),(1,p 0x63182108)] ?_
  decide +kernel

theorem step423897 : Forces 13 101 15 [1,4,0,12,7,0,6,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423898 : Forces 13 101 15 [1,4,14,12,7,0,6,9,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step448132 : Forces 13 101 17 [1,4,0,12,7,14,6,9,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448133 : Forces 13 101 17 [1,4,16,12,7,14,6,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step448134 : Forces 13 101 17 [1,4,0,12,7,14,6,9,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step441044 : Forces 13 101 16 [1,4,0,12,7,14,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step448132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423899 : Forces 13 101 15 [1,4,0,12,7,14,6,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441044
  decide +kernel

theorem step423900 : Forces 13 101 15 [1,4,0,12,7,0,6,9,14,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step387157 : Forces 13 101 14 [1,4,0,12,7,0,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423898⟩, True.intro⟩, True.intro⟩, step423899⟩, True.intro⟩, True.intro⟩, step423900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318133 : Forces 13 101 13 [1,4,0,12,7,0,6,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387157
  decide +kernel

theorem step423901 : Forces 13 101 15 [1,4,0,0,7,12,6,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step423902 : Forces 13 101 15 [1,4,14,0,7,12,6,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step448135 : Forces 13 101 17 [1,4,0,14,7,12,6,9,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448136 : Forces 13 101 17 [1,4,16,14,7,12,6,9,0,3,8,2] [] Required := by
  refine collision 1 4 4 8 34 ?_
  decide +kernel

theorem step448137 : Forces 13 101 17 [1,4,0,14,7,12,6,9,16,3,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step441045 : Forces 13 101 16 [1,4,0,14,7,12,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step448135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423903 : Forces 13 101 15 [1,4,0,14,7,12,6,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441045
  decide +kernel

theorem step423904 : Forces 13 101 15 [1,4,0,0,7,12,6,9,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387158 : Forces 13 101 14 [1,4,0,0,7,12,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423902⟩, step423903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318134 : Forces 13 101 13 [1,4,0,0,7,12,6,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387158
  decide +kernel

theorem step318135 : Forces 13 101 13 [1,4,0,0,7,0,6,9,12,3,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step224762 : Forces 13 101 12 [1,4,0,0,7,0,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318132⟩, step318133⟩, True.intro⟩, step318134⟩, True.intro⟩, True.intro⟩, step318135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146120 : Forces 13 101 11 [1,4,0,0,7,0,6,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224762
  decide +kernel

theorem step84934 : Forces 13 101 10 [1,4,0,0,7,0,6,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146120
  decide +kernel

theorem step84935 : Forces 13 101 10 [1,4,0,0,7,0,6,0,9,3,8,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step40858 : Forces 13 101 9 [1,4,0,0,7,0,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84931⟩, step84932⟩, True.intro⟩, step84933⟩, True.intro⟩, step84934⟩, step84935⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18397 : Forces 13 101 8 [1,4,0,0,7,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40853⟩, step40854⟩, True.intro⟩, step40855⟩, True.intro⟩, step40856⟩, step40857⟩, True.intro⟩, step40858⟩, True.intro⟩
  decide +kernel

theorem step40859 : Forces 13 101 9 [1,4,0,0,0,7,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step40860 : Forces 13 101 9 [1,4,8,0,0,7,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step84936 : Forces 13 101 10 [1,4,0,8,0,7,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84937 : Forces 13 101 10 [1,4,9,8,0,7,6,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step146121 : Forces 13 101 11 [1,4,0,8,9,7,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146122 : Forces 13 101 11 [1,4,10,8,9,7,6,0,0,3,0,2] [] Required := by
  refine collision 1 4 4 7 22 ?_
  decide +kernel

theorem step146123 : Forces 13 101 11 [1,4,0,8,9,7,6,10,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146124 : Forces 13 101 11 [1,4,0,8,9,7,6,0,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146125 : Forces 13 101 11 [1,4,0,8,9,7,6,0,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84938 : Forces 13 101 10 [1,4,0,8,9,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146123⟩, step146124⟩, True.intro⟩, step146125⟩, True.intro⟩
  decide +kernel

theorem step146126 : Forces 13 101 11 [1,4,0,8,0,7,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146127 : Forces 13 101 11 [1,4,10,8,0,7,6,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224763 : Forces 13 101 12 [1,4,0,8,10,7,6,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224764 : Forces 13 101 12 [1,4,11,8,10,7,6,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224765 : Forces 13 101 12 [1,4,0,8,10,7,6,9,11,3,0,2] [] Required := by
  refine collision 4 7 7 10 23 ?_
  decide +kernel

theorem step224766 : Forces 13 101 12 [1,4,0,8,10,7,6,9,0,3,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step146128 : Forces 13 101 11 [1,4,0,8,10,7,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224765⟩, True.intro⟩, step224766⟩, True.intro⟩
  decide +kernel

theorem step146129 : Forces 13 101 11 [1,4,0,8,0,7,6,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146130 : Forces 13 101 11 [1,4,0,8,0,7,6,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84939 : Forces 13 101 10 [1,4,0,8,0,7,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146127⟩, True.intro⟩, step146128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146129⟩, True.intro⟩, step146130⟩, True.intro⟩
  decide +kernel

theorem step84940 : Forces 13 101 10 [1,4,0,8,0,7,6,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146131 : Forces 13 101 11 [1,4,0,8,0,7,6,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step146132 : Forces 13 101 11 [1,4,10,8,0,7,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step146133 : Forces 13 101 11 [1,4,0,8,10,7,6,0,0,3,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x54842018c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step441046 : Forces 13 101 16 [1,4,0,8,0,7,6,10,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step441047 : Forces 13 101 16 [1,4,15,8,0,7,6,10,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step441048 : Forces 13 101 16 [1,4,0,8,15,7,6,10,0,3,9,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step441049 : Forces 13 101 16 [1,4,0,8,0,7,6,10,15,3,9,2] [] Required := by
  refine priced 1 [(1,p 0x529418c6)] ?_
  decide +kernel

theorem step423905 : Forces 13 101 15 [1,4,0,8,0,7,6,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step441046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441047⟩, True.intro⟩, step441048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387159 : Forces 13 101 14 [1,4,0,8,0,7,6,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423905
  decide +kernel

theorem step318136 : Forces 13 101 13 [1,4,0,8,0,7,6,10,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step387159
  decide +kernel

theorem step224767 : Forces 13 101 12 [1,4,0,8,0,7,6,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318136
  decide +kernel

theorem step146134 : Forces 13 101 11 [1,4,0,8,0,7,6,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224767
  decide +kernel

theorem step146135 : Forces 13 101 11 [1,4,0,8,0,7,6,0,10,3,9,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step84941 : Forces 13 101 10 [1,4,0,8,0,7,6,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146132⟩, True.intro⟩, step146133⟩, True.intro⟩, True.intro⟩, step146134⟩, step146135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40861 : Forces 13 101 9 [1,4,0,8,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84937⟩, True.intro⟩, step84938⟩, True.intro⟩, True.intro⟩, step84939⟩, step84940⟩, True.intro⟩, step84941⟩, True.intro⟩
  decide +kernel

theorem step84942 : Forces 13 101 10 [1,4,0,0,8,7,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step84943 : Forces 13 101 10 [1,4,9,0,8,7,6,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step146136 : Forces 13 101 11 [1,4,0,9,8,7,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146137 : Forces 13 101 11 [1,4,10,9,8,7,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146138 : Forces 13 101 11 [1,4,0,9,8,7,6,10,0,3,0,2] [] Required := by
  refine priced 10006 [(152,p 0xc98b519312818938a498524a3c718838c2),(303,p 0xc98b519312818938a498524a34618830c2),(1363,p 0x64c5a852521c318818c2)] ?_
  decide +kernel

theorem step146139 : Forces 13 101 11 [1,4,0,9,8,7,6,0,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146140 : Forces 13 101 11 [1,4,0,9,8,7,6,0,0,3,10,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step84944 : Forces 13 101 10 [1,4,0,9,8,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146138⟩, step146139⟩, True.intro⟩, step146140⟩, True.intro⟩
  decide +kernel

theorem step84945 : Forces 13 101 10 [1,4,0,0,8,7,6,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step146141 : Forces 13 101 11 [1,4,0,0,8,7,6,0,9,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step146142 : Forces 13 101 11 [1,4,10,0,8,7,6,0,9,3,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step146143 : Forces 13 101 11 [1,4,0,10,8,7,6,0,9,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146144 : Forces 13 101 11 [1,4,0,0,8,7,6,10,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step146145 : Forces 13 101 11 [1,4,0,0,8,7,6,0,9,3,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step84946 : Forces 13 101 10 [1,4,0,0,8,7,6,0,9,3,0,2] [] Required := by
  refine splitGap ?_ step146141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146142⟩, step146143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146144⟩, True.intro⟩, True.intro⟩, step146145⟩, True.intro⟩
  decide +kernel

theorem step84947 : Forces 13 101 10 [1,4,0,0,8,7,6,0,0,3,9,2] [] Required := by
  refine priced 5 [(1,p 0x2a890838b1c318818c2),(1,p 0x55121071618c6),(1,p 0x1321081218c6)] ?_
  decide +kernel

theorem step40862 : Forces 13 101 9 [1,4,0,0,8,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84943⟩, step84944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84945⟩, step84946⟩, True.intro⟩, step84947⟩, True.intro⟩
  decide +kernel

theorem step84948 : Forces 13 101 10 [1,4,0,0,0,7,6,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step84949 : Forces 13 101 10 [1,4,9,0,0,7,6,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146146 : Forces 13 101 11 [1,4,0,9,0,7,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146147 : Forces 13 101 11 [1,4,10,9,0,7,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224768 : Forces 13 101 12 [1,4,0,9,10,7,6,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224769 : Forces 13 101 12 [1,4,11,9,10,7,6,8,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c),(1,p 0x3262d46494a04a4e),(1,p 0x19316a264a50)] ?_
  decide +kernel

theorem step224770 : Forces 13 101 12 [1,4,0,9,10,7,6,8,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224771 : Forces 13 101 12 [1,4,0,9,10,7,6,8,0,3,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step146148 : Forces 13 101 11 [1,4,0,9,10,7,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224770⟩, True.intro⟩, step224771⟩, True.intro⟩
  decide +kernel

theorem step146149 : Forces 13 101 11 [1,4,0,9,0,7,6,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146150 : Forces 13 101 11 [1,4,0,9,0,7,6,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84950 : Forces 13 101 10 [1,4,0,9,0,7,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146147⟩, True.intro⟩, step146148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146149⟩, True.intro⟩, step146150⟩, True.intro⟩
  decide +kernel

theorem step146151 : Forces 13 101 11 [1,4,0,0,9,7,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step146152 : Forces 13 101 11 [1,4,10,0,9,7,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224772 : Forces 13 101 12 [1,4,0,10,9,7,6,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224773 : Forces 13 101 12 [1,4,11,10,9,7,6,8,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step224774 : Forces 13 101 12 [1,4,0,10,9,7,6,8,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224775 : Forces 13 101 12 [1,4,0,10,9,7,6,8,0,3,11,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step146153 : Forces 13 101 11 [1,4,0,10,9,7,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224774⟩, True.intro⟩, step224775⟩, True.intro⟩
  decide +kernel

theorem step146154 : Forces 13 101 11 [1,4,0,0,9,7,6,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step146155 : Forces 13 101 11 [1,4,0,0,9,7,6,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84951 : Forces 13 101 10 [1,4,0,0,9,7,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146152⟩, step146153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146154⟩, True.intro⟩, step146155⟩, True.intro⟩
  decide +kernel

theorem step84952 : Forces 13 101 10 [1,4,0,0,0,7,6,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84953 : Forces 13 101 10 [1,4,0,0,0,7,6,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40863 : Forces 13 101 9 [1,4,0,0,0,7,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84949⟩, step84950⟩, step84951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84952⟩, True.intro⟩, step84953⟩, True.intro⟩
  decide +kernel

theorem step84954 : Forces 13 101 10 [1,4,0,0,0,7,6,0,8,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step84955 : Forces 13 101 10 [1,4,9,0,0,7,6,0,8,3,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step84956 : Forces 13 101 10 [1,4,0,9,0,7,6,0,8,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step146156 : Forces 13 101 11 [1,4,0,0,9,7,6,0,8,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step318137 : Forces 13 101 13 [1,4,10,0,9,7,6,0,8,3,0,2] [12] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step318138 : Forces 13 101 13 [1,4,10,12,9,7,6,0,8,3,0,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step318139 : Forces 13 101 13 [1,4,10,0,9,7,6,12,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step318140 : Forces 13 101 13 [1,4,10,0,9,7,6,0,8,3,12,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step224776 : Forces 13 101 12 [1,4,10,0,9,7,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step318137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318138⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318139⟩, True.intro⟩, True.intro⟩, step318140⟩, True.intro⟩
  decide +kernel

theorem step146157 : Forces 13 101 11 [1,4,10,0,9,7,6,0,8,3,0,2] [] Required := by
  refine advance 8 10 ?_ step224776
  decide +kernel

theorem step146158 : Forces 13 101 11 [1,4,0,10,9,7,6,0,8,3,0,2] [] Required := by
  refine priced 5001 [(682,p 0x64c5a862d254a41c420c2c418820c2),(227,p 0xc98b50842018c6)] ?_
  decide +kernel

theorem step146159 : Forces 13 101 11 [1,4,0,0,9,7,6,10,8,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step146160 : Forces 13 101 11 [1,4,0,0,9,7,6,0,8,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step84957 : Forces 13 101 10 [1,4,0,0,9,7,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step146156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146157⟩, step146158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146159⟩, True.intro⟩, True.intro⟩, step146160⟩, True.intro⟩
  decide +kernel

theorem step84958 : Forces 13 101 10 [1,4,0,0,0,7,6,9,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step84959 : Forces 13 101 10 [1,4,0,0,0,7,6,0,8,3,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40864 : Forces 13 101 9 [1,4,0,0,0,7,6,0,8,3,0,2] [] Required := by
  refine splitGap ?_ step84954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84955⟩, step84956⟩, step84957⟩, True.intro⟩, True.intro⟩, step84958⟩, True.intro⟩, True.intro⟩, step84959⟩, True.intro⟩
  decide +kernel

theorem step40865 : Forces 13 101 9 [1,4,0,0,0,7,6,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step18398 : Forces 13 101 8 [1,4,0,0,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40860⟩, step40861⟩, step40862⟩, True.intro⟩, True.intro⟩, step40863⟩, step40864⟩, True.intro⟩, step40865⟩, True.intro⟩
  decide +kernel

end Pure13L101

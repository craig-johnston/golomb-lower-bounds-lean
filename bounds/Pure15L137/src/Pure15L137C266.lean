import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1072 : Forces 15 137 8 [1,0,0,0,0,4,0,6,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb25a5054939889e6962882),(2,p 0xebabae52504c839879a4922082),(2,p 0xeaeaaa4a5044739869238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2933 : Forces 15 137 10 [1,7,0,0,0,4,0,6,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f34518828c2),(2,p 0x75d5d729282641cc3cd24418820c2),(2,p 0x75755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7130 : Forces 15 137 11 [1,7,9,0,0,4,0,6,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7131 : Forces 15 137 11 [1,7,9,10,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3acaea94941120e61a3148)] ?_
  decide +kernel

theorem step7132 : Forces 15 137 11 [1,7,9,0,10,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(279,p 0x1d75d74c4a0a94730939478c41862083102),(308,p 0x1d75d5cb4a0a92730939478c41862083102),(167,p 0x1d75d5cb4a0992730839468c41852082902),(531,p 0xeaeba64a504473982108),(168,p 0xeaeaa64a503c73982108)] ?_
  decide +kernel

theorem step7133 : Forces 15 137 11 [1,7,9,0,0,4,10,6,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step7134 : Forces 15 137 11 [1,7,9,0,0,4,0,6,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step16040 : Forces 15 137 12 [1,7,9,0,0,4,0,6,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step16041 : Forces 15 137 12 [1,7,9,11,0,4,0,6,0,10,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step16042 : Forces 15 137 12 [1,7,9,0,11,4,0,6,0,10,0,0,3,2] [] Required := by
  refine priced 10000 [(282,p 0xeba72d464b4a0a94730939478c41862083102),(563,p 0xeba72d45cb4a0992730839468c41852082902),(563,p 0x7572d6a2a4a504473982108),(141,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step16043 : Forces 15 137 12 [1,7,9,0,0,4,11,6,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step16044 : Forces 15 137 12 [1,7,9,0,0,4,0,6,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step16045 : Forces 15 137 12 [1,7,9,0,0,4,0,6,0,10,11,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step16046 : Forces 15 137 12 [1,7,9,0,0,4,0,6,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7135 : Forces 15 137 11 [1,7,9,0,0,4,0,6,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step16040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16041⟩, step16042⟩, True.intro⟩, step16043⟩, True.intro⟩, step16044⟩, True.intro⟩, step16045⟩, step16046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7136 : Forces 15 137 11 [1,7,9,0,0,4,0,6,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(42,p 0x1d398b3ae9694172ce62688e41862083102),(460,p 0x1d398b3ab96941324e62268c41852082902),(544,p 0x1d398b36b96941324e62268a41842082102),(126,p 0x1d398b2eb94941324e62268841842082102),(41,p 0x1d398b2eb94941324e61e58841842082102)] ?_
  decide +kernel

theorem step7137 : Forces 15 137 11 [1,7,9,0,0,4,0,6,0,0,0,10,3,2] [] Required := by
  refine priced 10000 [(484,p 0xebab96941324e62268c41852082902),(322,p 0xeb6b94941320e61e68a41842082102),(323,p 0xeaea94941120e61a68841842082102),(968,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step2934 : Forces 15 137 10 [1,7,9,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7131⟩, step7132⟩, True.intro⟩, step7133⟩, True.intro⟩, step7134⟩, step7135⟩, step7136⟩, step7137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2935 : Forces 15 137 10 [1,7,0,9,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x3aebae96941528e622414834618830c2),(1,p 0x3aebad96941528e622414834618830c2),(1,p 0x3aeb2b94941324e61e314824418820c2),(1,p 0x3aeaea94941320e61e314824418820c2),(1,p 0x3aeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step2936 : Forces 15 137 10 [1,7,0,0,9,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(257,p 0x3aebae96941528e612728f34618830c2),(314,p 0x3aebac96941528e612728f34618830c2),(58,p 0x3aebab96941324e610728d34518828c2),(171,p 0x3aebab94941324e610728d2c418820c2),(57,p 0x3aeaea92941120e60e728d24318818c2),(114,p 0x3aeaea92941120e60e728b24318818c2),(229,p 0x1d5d54c94a078e73091c318818c2)] ?_
  decide +kernel

theorem step2937 : Forces 15 137 10 [1,7,0,0,0,4,9,6,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

theorem step2938 : Forces 15 137 10 [1,7,0,0,0,4,0,6,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(326,p 0x3aeba729231482a51cc4cf34618830c2),(109,p 0x3aeba6a922d482a51cc4cf34618830c2),(108,p 0x3aeae5a9229482649cc3cd34418820c2),(544,p 0x3aeae5a9229482649cc3cd24418820c2),(217,p 0x75754a52439ce3491c318818c2)] ?_
  decide +kernel

theorem step7138 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16047 : Forces 15 137 12 [1,7,10,0,0,4,0,6,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step16048 : Forces 15 137 12 [1,7,10,11,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step16049 : Forces 15 137 12 [1,7,10,0,11,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 10000 [(282,p 0xeba72d464b4a0a94730939478c41862083102),(563,p 0xeba72d45cb4a0992730839468c41852082902),(563,p 0x7572d6a2a4a504473982108),(141,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step16050 : Forces 15 137 12 [1,7,10,0,0,4,11,6,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step16051 : Forces 15 137 12 [1,7,10,0,0,4,0,6,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step16052 : Forces 15 137 12 [1,7,10,0,0,4,0,6,0,9,11,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step27866 : Forces 15 137 13 [1,7,10,0,0,4,0,6,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step27867 : Forces 15 137 13 [1,7,10,12,0,4,0,6,0,9,0,11,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27868 : Forces 15 137 13 [1,7,10,0,12,4,0,6,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step27869 : Forces 15 137 13 [1,7,10,0,0,4,12,6,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step27870 : Forces 15 137 13 [1,7,10,0,0,4,0,6,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step27871 : Forces 15 137 13 [1,7,10,0,0,4,0,6,0,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step16053 : Forces 15 137 12 [1,7,10,0,0,4,0,6,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step27866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27867⟩, step27868⟩, True.intro⟩, step27869⟩, True.intro⟩, step27870⟩, True.intro⟩, step27871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7139 : Forces 15 137 11 [1,7,10,0,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step16047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16048⟩, step16049⟩, True.intro⟩, step16050⟩, True.intro⟩, step16051⟩, True.intro⟩, step16052⟩, step16053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7140 : Forces 15 137 11 [1,7,0,10,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d74e5a8e98941528e626414834618830c2),(1,p 0x1d74e5a8c96941528e622414834618830c2),(1,p 0x1d74e5a8b96941528e622394834418820c2),(2,p 0x1d74b5a8a94941320e61a314824418820c2),(1,p 0x1d74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step7141 : Forces 15 137 11 [1,7,0,0,10,4,0,6,0,9,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a8d96941528e612728f34618830c2),(1,p 0x1d74e5a8b94941324e610728d2c418820c2),(1,p 0xe96b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step7142 : Forces 15 137 11 [1,7,0,0,0,4,10,6,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step7143 : Forces 15 137 11 [1,7,0,0,0,4,0,6,10,9,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x1d74e5a872d231682a51cc4cf34618830c2),(1,p 0x1d74e5a872d22d682a51cc4cf34618830c2),(2,p 0xeba5ad42d692649cc3cd24418820c2),(1,p 0x1d2d6b1e39cc34924318818c2)] ?_
  decide +kernel

theorem step7144 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step16054 : Forces 15 137 12 [1,7,0,0,0,4,0,6,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step27872 : Forces 15 137 13 [1,7,11,0,0,4,0,6,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e62278c41852082902),(2,p 0x74b5a8b94941320e61e68841842082102),(2,p 0xb5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step27873 : Forces 15 137 13 [1,7,11,12,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27874 : Forces 15 137 13 [1,7,11,0,12,4,0,6,0,9,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b12948739c2108)] ?_
  decide +kernel

theorem step27875 : Forces 15 137 13 [1,7,11,0,0,4,12,6,0,9,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step27876 : Forces 15 137 13 [1,7,11,0,0,4,0,6,12,9,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step27877 : Forces 15 137 13 [1,7,11,0,0,4,0,6,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e62278c41852082902),(2,p 0xb94941320e61e68841842082102),(2,p 0xa9294111ce61a2108)] ?_
  decide +kernel

theorem step16055 : Forces 15 137 12 [1,7,11,0,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step27872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27873⟩, step27874⟩, True.intro⟩, step27875⟩, True.intro⟩, step27876⟩, True.intro⟩, step27877⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16056 : Forces 15 137 12 [1,7,0,11,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(186,p 0x74c5a8a94941320e61e314824418820c2),(555,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step16057 : Forces 15 137 12 [1,7,0,0,11,4,0,6,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step16058 : Forces 15 137 12 [1,7,0,0,0,4,11,6,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step16059 : Forces 15 137 12 [1,7,0,0,0,4,0,6,11,9,0,10,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step16060 : Forces 15 137 12 [1,7,0,0,0,4,0,6,0,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7145 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step16054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16055⟩, step16056⟩, step16057⟩, True.intro⟩, step16058⟩, True.intro⟩, step16059⟩, True.intro⟩, step16060⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2939 : Forces 15 137 10 [1,7,0,0,0,4,0,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7139⟩, step7140⟩, step7141⟩, True.intro⟩, step7142⟩, True.intro⟩, step7143⟩, True.intro⟩, step7144⟩, step7145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2940 : Forces 15 137 10 [1,7,0,0,0,4,0,6,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(40,p 0x3a73167592d282a51cc4d134618830c2),(80,p 0x3a73167592d282a49cc4cd34618830c2),(159,p 0x3a73167572d282649cc44d34618830c2),(797,p 0x3a73166d72d282649cc44d2c418820c2),(40,p 0x3a731665729282649cc44d2c418820c2),(119,p 0x3a73165d729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step7146 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7147 : Forces 15 137 11 [1,7,10,0,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine priced 10000 [(484,p 0xebab96941324e62268c41852082902),(322,p 0xeb6b94941320e61e68a41842082102),(323,p 0xeaea94941120e61a68841842082102),(968,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7148 : Forces 15 137 11 [1,7,0,10,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine priced 10002 [(133,p 0xebae9a941528e626414834618830c2),(67,p 0xebae98941528e626414834618830c2),(133,p 0xebae96941528e622414834618830c2),(67,p 0xebae96941528e622394834618830c2),(67,p 0xeb6a94941320e61e314824418820c2),(733,p 0xeaea94941320e61e314824418820c2),(67,p 0xeaea94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step7149 : Forces 15 137 11 [1,7,0,0,10,4,0,6,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 11 14 14 ?_
  decide +kernel

theorem step7150 : Forces 15 137 11 [1,7,0,0,0,4,10,6,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 11 14 14 ?_
  decide +kernel

theorem step7151 : Forces 15 137 11 [1,7,0,0,0,4,0,6,10,0,0,9,3,2] [] Required := by
  refine priced 10004 [(388,p 0xeba729235482a51cc4d134618830c2),(77,p 0xeb65a9229482649cc3cd24418820c2),(543,p 0xeae529229482641cc3cd24418820c2),(77,p 0xeae529229482641cc34d24418820c2),(78,p 0x65529491e39cc3491c318818c2),(310,p 0x5d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step16061 : Forces 15 137 12 [1,7,0,0,0,4,0,6,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16062 : Forces 15 137 12 [1,7,11,0,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x74c5a8a94941120e61e68841842082102),(714,p 0xb5aca9294111ce61a2108),(714,p 0x2d6b2a4a501ce71a2108)] ?_
  decide +kernel

theorem step16063 : Forces 15 137 12 [1,7,0,11,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(186,p 0x74c5a8a94941320e61e314824418820c2),(555,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step16064 : Forces 15 137 12 [1,7,0,0,11,4,0,6,0,10,0,9,3,2] [] Required := by
  refine priced 9999 [(526,p 0x74e5a8e96941528e612729134618830c2),(527,p 0x74b5a8a94941120e60e728d24318818c2),(526,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step16065 : Forces 15 137 12 [1,7,0,0,0,4,11,6,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(135,p 0x74e5a8c96940a49c524c4d13c618830c2),(541,p 0x74e5a8b94940a49c524c44f2c418820c2),(540,p 0x3a62d454a4a04a4e3cd24418820c2),(203,p 0x2d6b2a4a503491c318818c2),(203,p 0xb5ac4a523491c318818c2)] ?_
  decide +kernel

theorem step16066 : Forces 15 137 12 [1,7,0,0,0,4,0,6,11,10,0,9,3,2] [] Required := by
  refine priced 10000 [(450,p 0x74e5a872d239682a51cc4d134618830c2),(181,p 0x3a72d42d692649cc3cd24418820c2),(540,p 0x2d6b2239cc3491c318818c2),(631,p 0x2d6b1e39cc3491c318818c2),(1441,p 0x2108)] ?_
  decide +kernel

theorem step16067 : Forces 15 137 12 [1,7,0,0,0,4,0,6,0,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7152 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step16061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16062⟩, step16063⟩, step16064⟩, True.intro⟩, step16065⟩, True.intro⟩, step16066⟩, True.intro⟩, step16067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7153 : Forces 15 137 11 [1,7,0,0,0,4,0,6,0,0,10,9,3,2] [] Required := by
  refine priced 9998 [(25,p 0x75d39282a49cc4d134618830c2),(274,p 0x75d39282a49cc4cf34618830c2),(24,p 0x75931282a49cc4cf34618830c2),(224,p 0x65729282641cc44d24418820c2),(174,p 0x65529282641cc44d24418820c2),(224,p 0x65529282641cc3cd24418820c2),(224,p 0x5d529282241cc34d24418820c2),(348,p 0x5d325282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step2941 : Forces 15 137 10 [1,7,0,0,0,4,0,6,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step7146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7147⟩, step7148⟩, step7149⟩, True.intro⟩, step7150⟩, True.intro⟩, step7151⟩, step7152⟩, step7153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1634 : Forces 15 137 9 [1,7,0,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2934⟩, step2935⟩, step2936⟩, True.intro⟩, step2937⟩, True.intro⟩, step2938⟩, step2939⟩, step2940⟩, step2941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1073 : Forces 15 137 8 [1,7,0,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1634
  decide +kernel

theorem step1635 : Forces 15 137 9 [1,0,7,0,0,4,0,6,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f1883162882),(2,p 0x75d5d729282641cc3cd1083122082),(2,p 0x1d5d55494a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step7154 : Forces 15 137 11 [1,8,7,0,0,4,0,6,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7155 : Forces 15 137 11 [1,8,7,10,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3acaea94941120e61a3148)] ?_
  decide +kernel

theorem step7156 : Forces 15 137 11 [1,8,7,0,10,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(279,p 0x1d75d74c4a0a94730939478c41862083102),(308,p 0x1d75d5cb4a0a92730939478c41862083102),(167,p 0x1d75d5cb4a0992730839468c41852082902),(531,p 0xeaeba64a504473982108),(168,p 0xeaeaa64a503c73982108)] ?_
  decide +kernel

theorem step7157 : Forces 15 137 11 [1,8,7,0,0,4,10,6,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step7158 : Forces 15 137 11 [1,8,7,0,0,4,0,6,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step7159 : Forces 15 137 11 [1,8,7,0,0,4,0,6,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step7160 : Forces 15 137 11 [1,8,7,0,0,4,0,6,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(42,p 0x1d398b3ae9694172ce62688e41862083102),(460,p 0x1d398b3ab96941324e62268c41852082902),(544,p 0x1d398b36b96941324e62268a41842082102),(126,p 0x1d398b2eb94941324e62268841842082102),(41,p 0x1d398b2eb94941324e61e58841842082102)] ?_
  decide +kernel

theorem step7161 : Forces 15 137 11 [1,8,7,0,0,4,0,6,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2942 : Forces 15 137 10 [1,8,7,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7155⟩, step7156⟩, True.intro⟩, step7157⟩, True.intro⟩, step7158⟩, step7159⟩, step7160⟩, step7161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1636 : Forces 15 137 9 [1,8,7,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step2942
  decide +kernel

theorem step1637 : Forces 15 137 9 [1,0,7,8,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(737,p 0x3aebab96941524e622314818a3162882),(210,p 0x3aeb2b96941324e622314814a3122082),(106,p 0x1d75754a4a0990730d14a4122082),(315,p 0x75755525282239cc18a50e1882),(106,p 0x1d5d54c94a041ce18a50e1882)] ?_
  decide +kernel

theorem step1638 : Forces 15 137 9 [1,0,7,0,8,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x3aebae98941528e61472911c831a3082),(115,p 0x3aebab96941324e612728d18831a3082),(402,p 0x3aebab94941324e610728d1883122082),(172,p 0x75755325282239cc10840e1882),(58,p 0x1d5d54c94a039ce10840e1882),(172,p 0x325ad625290a1082)] ?_
  decide +kernel

theorem step1639 : Forces 15 137 9 [1,0,7,0,0,4,8,6,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(737,p 0x3aebab96940a49c4a4c44d1883162882),(210,p 0x3aeb2b96940949c4a4c44d1483122082),(106,p 0x1d75754a4a04a4e34b1083122082),(210,p 0xeaeaaa4a5034910830e1882),(105,p 0x3abaaa92940d10840e1882),(106,p 0x3abaa992940d10840e1882)] ?_
  decide +kernel

theorem step1640 : Forces 15 137 9 [1,0,7,0,0,4,0,6,8,0,0,0,3,2] [] Required := by
  refine priced 10006 [(426,p 0x3aeba729231482a51cc4cf18831a3082),(141,p 0x3aeae5a9229482649cc44d1883122082),(497,p 0x3aeae5a9229482641cc3cd1083122082),(142,p 0x1d5d529492241cc34910830e1882),(71,p 0x75754a52488e730d10840e1882)] ?_
  decide +kernel

theorem step1641 : Forces 15 137 9 [1,0,7,0,0,4,0,6,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(49,p 0x3ae9cb51d31282a51cc4d118831a3082),(414,p 0x3ae9cb51b2d282a51cc44f18831a3082),(415,p 0x3ae9cb51729282a49cc44d1883122082),(24,p 0x3ac96b51529282241cc34b1083122082),(147,p 0x3ac96b51529282241cc34910830e1882),(97,p 0xe96b59525282241cc34910830e1882),(98,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1642 : Forces 15 137 9 [1,0,7,0,0,4,0,6,0,0,8,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x3a73167592d282a49cc4cf1883162882),(1,p 0x3a73167572d282649cc44d1883122082),(1,p 0x3a73166d72d282649cc44d1883122082),(1,p 0x3a73165d729282641cc3cd1083122082)] ?_
  decide +kernel

theorem step1643 : Forces 15 137 9 [1,0,7,0,0,4,0,6,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1d75d2d282a51cc44f1c831a3082),(698,p 0x1d75729282649cc3cd1883122082),(233,p 0x1d65529282641cc3cd1883122082),(116,p 0x1755525282239cc34910830e1882),(581,p 0x5d55494a088e730d10840e1882),(116,p 0x5d55494a078e730d10840e1882)] ?_
  decide +kernel

theorem step1074 : Forces 15 137 8 [1,0,7,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1636⟩, True.intro⟩, step1637⟩, step1638⟩, True.intro⟩, step1639⟩, True.intro⟩, step1640⟩, step1641⟩, step1642⟩, step1643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1075 : Forces 15 137 8 [1,0,0,7,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(247,p 0x75d75d31282a51cc4c829069a3082),(154,p 0x75d7572d282a51cc44829069a3082),(93,p 0x75d75729282a51cc4472906922082),(139,p 0x75d65729282649cc3c62904922082),(123,p 0x75d65729282641cc3c62904922082),(77,p 0x75d5d729282641cc3c62904922082),(139,p 0x75d5d529282641cc3462904922082),(124,p 0x75d5d529282241cc3462904922082),(139,p 0x75b5d529282241cc3462904922082)] ?_
  decide +kernel

theorem step1076 : Forces 15 137 8 [1,0,0,0,7,4,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x75d75d31282a51cc28e52279a3082),(115,p 0x75d7572d282649cc24e51a69a3082),(402,p 0x75d75729282649cc20e51a6922082),(172,p 0x3abaa99294111ce61238e1882),(58,p 0xeaeaa64a501ce71238e1882),(172,p 0xc96b5894a438a1082)] ?_
  decide +kernel

theorem step1077 : Forces 15 137 8 [1,0,0,0,0,4,7,6,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(71,p 0x75d75d2d2816938b498aa279e3882),(7,p 0x75d75d2d2816938a4989a279e3882),(161,p 0x75d75d2d2816938a49899e79e3882),(7,p 0x75d75d2d2814938a49899e79e3882),(414,p 0x75d757292814938949889e5922082),(233,p 0x3aeaeb94940949c79a4922082),(181,p 0x3aeaeb92940949c7964922082),(91,p 0x75754a4a469248e1882),(97,p 0x75754a4a469238e1882),(91,p 0x75754a4a459238e1882)] ?_
  decide +kernel

theorem step1078 : Forces 15 137 8 [1,0,0,0,0,4,0,6,7,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0x75d74e524729054a39899e79a3082),(215,p 0x75d74e5245a9054a39899e79a3082),(107,p 0x75d74e5245a9054a39899e69a3082),(645,p 0x75d5cb52452904c839879a4922082),(215,p 0x3abaa529244739869238e1882)] ?_
  decide +kernel

theorem step1079 : Forces 15 137 8 [1,0,0,0,0,4,0,6,0,7,0,0,3,2] [] Required := by
  refine priced 9999 [(49,p 0x75d396a3a625054a3989a269a3082),(414,p 0x75d396a365a5054a39889e69a3082),(415,p 0x75d396a2e525054939889a6922082),(24,p 0x7592d6a2a52504483986964922082),(147,p 0x7592d6a2a525044839869248e1882),(97,p 0x1d2d6b2a4a5044839869248e1882),(98,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1080 : Forces 15 137 8 [1,0,0,0,0,4,0,6,0,0,7,0,3,2] [] Required := by
  refine priced 10001 [(137,p 0x74e62ceb25a5054939899e6962882),(171,p 0x74e62ceae5a5054939899a6962882),(137,p 0x74e62ceae5a5054939889a6962882),(137,p 0x74e62ceae5a504c939889a6962882),(34,p 0x74e62ceae5a504c939889a5922082),(309,p 0x74e62cdae5a504c939889a5922082),(68,p 0x74e62cbae52504c839879a5922082),(103,p 0x74e62cbae52504c839879a4922082),(68,p 0x74e62cbaa52504c83986964922082),(69,p 0x74e62cbaa52504c839869648e1882)] ?_
  decide +kernel

theorem step1081 : Forces 15 137 8 [1,0,0,0,0,4,0,6,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(112,p 0x3aeba6a5054a3989a269a3082),(150,p 0x3aeb25a5054a3988a269a3082),(309,p 0x3aeaa52504c939889a5922082),(141,p 0x3acaa525044839869a5922082),(599,p 0x3abaa525044839869a48e1882),(356,p 0x2eaaa4a5044739869238e1882),(243,p 0x2a992940739c59238a1082),(187,p 0x2a4a5210840a1082)] ?_
  decide +kernel

theorem step556 : Forces 15 137 7 [1,0,0,0,0,4,0,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1073⟩, step1074⟩, step1075⟩, step1076⟩, True.intro⟩, step1077⟩, True.intro⟩, step1078⟩, step1079⟩, step1080⟩, step1081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step557 : Forces 15 137 7 [1,0,0,0,0,4,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0xebae9ca49d54a39899e79a3082),(215,p 0xebae9ca49754a39899e79a3082),(107,p 0xebae9ca49754a39899e69a3082),(645,p 0xebab96a4954c839879a4922082),(215,p 0xeaea94a49344739869238e1882)] ?_
  decide +kernel

end Pure15L137

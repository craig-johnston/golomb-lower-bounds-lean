import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88610 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,0,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51931282e51cc4cf34618830c2),(4,p 0x8506b109ab5192d282e51cc44f34618830c2),(12,p 0x8506b0e9ab5192d282a49cc44f34518828c2),(8,p 0x84d6b0c98b51729282641cc3cb24418820c2),(4,p 0x35ad325ad429292239cc3491c318818c2),(2,p 0x35ad16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88611 : Forces 17 181 15 [1,3,14,0,0,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68b5ac4a521ce7162108)] ?_
  decide +kernel

theorem step109962 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e626394834618830c2),(4,p 0x42835884d5a8c96941728e622394834618830c2),(12,p 0x42835874d5a8c96941524e622394834518828c2),(8,p 0x426b5864c5a8b94941320e61e294824418820c2),(4,p 0x6b5a64b5a85252447398314a1c318818c2),(2,p 0x6b5a2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step109963 : Forces 17 181 16 [1,3,15,14,0,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c294a)] ?_
  decide +kernel

theorem step109964 : Forces 17 181 16 [1,3,0,14,15,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(270,p 0x2141ac4272d464c4a0b94730939441c83c618830c2),(271,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(270,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109965 : Forces 17 181 16 [1,3,0,14,0,9,15,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x2141ac4272d464c4a05a4e292626414834618830c2),(937,p 0x109cd619316a2e525025271e314824418820c2),(625,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step109966 : Forces 17 181 16 [1,3,0,14,0,9,0,8,15,10,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x2141ac4272d4316918b41728e626414834618830c2),(937,p 0x109cd619316a16b49320e61e314824418820c2),(625,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step138917 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step138918 : Forces 17 181 17 [1,3,16,14,0,9,0,8,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step138919 : Forces 17 181 17 [1,3,0,14,16,9,0,8,0,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step138920 : Forces 17 181 17 [1,3,0,14,0,9,16,8,0,10,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step138921 : Forces 17 181 17 [1,3,0,14,0,9,0,8,16,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(435,p 0x42835841ab1cd51728e626414834618830c2),(652,p 0x109cd61320e61a314824418820c2),(652,p 0xe738529418c6),(218,p 0x529418c6)] ?_
  decide +kernel

theorem step138922 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109967 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138918⟩, True.intro⟩, step138919⟩, True.intro⟩, step138920⟩, True.intro⟩, step138921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109968 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e626394834618830c2),(4,p 0x84d5a8c96941728e622394834618830c2),(12,p 0x74d5a8c96941524e622394834518828c2),(8,p 0x64c5a8b94941320e61e294824418820c2),(4,p 0x64b5a85252447398314a1c318818c2),(2,p 0x2d6b12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step88612 : Forces 17 181 15 [1,3,0,14,0,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109963⟩, True.intro⟩, step109964⟩, True.intro⟩, step109965⟩, True.intro⟩, step109966⟩, True.intro⟩, step109967⟩, True.intro⟩, step109968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109969 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step109970 : Forces 17 181 16 [1,3,15,0,14,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step109971 : Forces 17 181 16 [1,3,0,15,14,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10003 [(270,p 0x2141ac4272d464c4a0b94730939441c83c618830c2),(271,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(270,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109972 : Forces 17 181 16 [1,3,0,0,14,9,15,8,0,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step109973 : Forces 17 181 16 [1,3,0,0,14,9,0,8,15,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step109974 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x2141ac20d58e6a8c98941728e612729134618830c2)] ?_
  decide +kernel

theorem step109975 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98941728e612728f34618830c2),(4,p 0x84d5a8c96941728e610728f34618830c2),(12,p 0x74d5a8c96941524e610728f34518828c2),(8,p 0x64c5a8b94941320e60e728b24418820c2),(4,p 0xc96b50a4a488e73091c318818c2),(2,p 0x5ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88613 : Forces 17 181 15 [1,3,0,0,14,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109970⟩, step109971⟩, True.intro⟩, True.intro⟩, step109972⟩, True.intro⟩, step109973⟩, True.intro⟩, step109974⟩, True.intro⟩, step109975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109976 : Forces 17 181 16 [1,3,0,0,0,9,14,8,0,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49c524c4cf34618830c2),(4,p 0x42835884d5a8c96940b49c524c44f34618830c2),(12,p 0x42835874d5a8c96940a49c4a4c44f34518828c2),(8,p 0x2135ac3262d45ca4a04a4e3cb24418820c2),(4,p 0x6b5a64b5a852523491c318818c2),(2,p 0x1ad68b5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step109977 : Forces 17 181 16 [1,3,15,0,0,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad62529162108)] ?_
  decide +kernel

theorem step109978 : Forces 17 181 16 [1,3,0,15,0,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x2141ac4272d464c4a05a4e292626414834618830c2),(937,p 0x109cd619316a2e525025271e314824418820c2),(625,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step138923 : Forces 17 181 17 [1,3,0,0,15,9,14,8,0,10,0,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step138924 : Forces 17 181 17 [1,3,16,0,15,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step138925 : Forces 17 181 17 [1,3,0,16,15,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 31 ?_
  decide +kernel

theorem step138926 : Forces 17 181 17 [1,3,0,0,15,9,14,8,16,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step138927 : Forces 17 181 17 [1,3,0,0,15,9,14,8,0,10,16,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step138928 : Forces 17 181 17 [1,3,0,0,15,9,14,8,0,10,0,12,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step109979 : Forces 17 181 16 [1,3,0,0,15,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138924⟩, step138925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138926⟩, True.intro⟩, step138927⟩, True.intro⟩, step138928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109980 : Forces 17 181 16 [1,3,0,0,0,9,14,8,15,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step138929 : Forces 17 181 17 [1,3,0,0,0,9,14,8,0,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step138930 : Forces 17 181 17 [1,3,16,0,0,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step162740 : Forces 17 181 18 [1,3,0,16,0,9,14,8,0,10,15,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162741 : Forces 17 181 18 [1,3,17,16,0,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step162742 : Forces 17 181 18 [1,3,0,16,17,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x42835841ab1cd519312816938a4984a4a34618830c2)] ?_
  decide +kernel

theorem step162743 : Forces 17 181 18 [1,3,0,16,0,9,14,8,17,10,15,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step162744 : Forces 17 181 18 [1,3,0,16,0,9,14,8,0,10,15,12,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step138931 : Forces 17 181 17 [1,3,0,16,0,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162741⟩, True.intro⟩, step162742⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162744⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138932 : Forces 17 181 17 [1,3,0,0,16,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step138933 : Forces 17 181 17 [1,3,0,0,0,9,14,8,16,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(400,p 0x10a0d6106ac83544d134618830c2),(267,p 0x8506b06b5644d24418820c2),(1200,p 0x6b5a3491c318818c2)] ?_
  decide +kernel

theorem step138934 : Forces 17 181 17 [1,3,0,0,0,9,14,8,0,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109981 : Forces 17 181 16 [1,3,0,0,0,9,14,8,0,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138930⟩, step138931⟩, step138932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109982 : Forces 17 181 16 [1,3,0,0,0,9,14,8,0,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49c524c4cf34618830c2),(4,p 0x84d5a8c96940b49c524c44f34618830c2),(12,p 0x74d5a8c96940a49c4a4c44f34518828c2),(8,p 0x3262d45ca4a04a4e3cb24418820c2),(4,p 0x64b5a852523491c318818c2),(2,p 0xb5ac4a522c91c318818c2)] ?_
  decide +kernel

theorem step88614 : Forces 17 181 15 [1,3,0,0,0,9,14,8,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109977⟩, step109978⟩, step109979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109980⟩, True.intro⟩, step109981⟩, True.intro⟩, step109982⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109983 : Forces 17 181 16 [1,3,0,0,0,9,0,8,14,10,0,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d231682e51cc4cf34618830c2),(4,p 0x42835884d5a862d22d682e51cc44f34618830c2),(12,p 0x42835874d5a862d22d682a49cc44f34518828c2),(8,p 0x2135ac3262d42d692641cc3cb24418820c2),(4,p 0x1ad6992d6a2239cc3491c318818c2),(2,p 0x1ad68b5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step109984 : Forces 17 181 16 [1,3,15,0,0,9,0,8,14,10,0,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad61ce7162108)] ?_
  decide +kernel

theorem step109985 : Forces 17 181 16 [1,3,0,15,0,9,0,8,14,10,0,12,0,6,5,2] [] Required := by
  refine priced 10005 [(313,p 0x2141ac4272d4316918b41728e626414834618830c2),(937,p 0x109cd619316a16b49320e61e314824418820c2),(625,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step109986 : Forces 17 181 16 [1,3,0,0,15,9,0,8,14,10,0,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step109987 : Forces 17 181 16 [1,3,0,0,0,9,15,8,14,10,0,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step138935 : Forces 17 181 17 [1,3,0,0,0,9,0,8,14,10,15,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa2e51cc4cf34618830c2),(4,p 0x8506b0835635aa2e51cc44f34618830c2),(12,p 0x8506b0735635aa2a49cc44f34518828c2),(8,p 0x2135ac2641cc3cb24418820c2),(4,p 0x35ad2239cc3491c318818c2),(2,p 0xd6b439ce2c91c318818c2)] ?_
  decide +kernel

theorem step138936 : Forces 17 181 17 [1,3,16,0,0,9,0,8,14,10,15,12,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x109cd61320e61a58841842082102),(1666,p 0x1ce7162108)] ?_
  decide +kernel

theorem step138937 : Forces 17 181 17 [1,3,0,16,0,9,0,8,14,10,15,12,0,6,5,2] [] Required := by
  refine priced 10003 [(435,p 0x42835841ab1cd51728e626414834618830c2),(652,p 0x109cd61320e61a314824418820c2),(652,p 0xe738529418c6),(218,p 0x529418c6)] ?_
  decide +kernel

theorem step138938 : Forces 17 181 17 [1,3,0,0,16,9,0,8,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step138939 : Forces 17 181 17 [1,3,0,0,0,9,16,8,14,10,15,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step138940 : Forces 17 181 17 [1,3,0,0,0,9,0,8,14,10,15,12,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109988 : Forces 17 181 16 [1,3,0,0,0,9,0,8,14,10,15,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138936⟩, step138937⟩, step138938⟩, True.intro⟩, step138939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109989 : Forces 17 181 16 [1,3,0,0,0,9,0,8,14,10,0,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d231682e51cc4cf34618830c2),(4,p 0x84d5a862d22d682e51cc44f34618830c2),(12,p 0x74d5a862d22d682a49cc44f34518828c2),(8,p 0x3262d42d692641cc3cb24418820c2),(4,p 0x192d6a2239cc3491c318818c2),(2,p 0xb5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step88615 : Forces 17 181 15 [1,3,0,0,0,9,0,8,14,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109984⟩, step109985⟩, step109986⟩, True.intro⟩, step109987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109988⟩, True.intro⟩, step109989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109990 : Forces 17 181 16 [1,3,0,0,0,9,0,8,0,10,14,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step109991 : Forces 17 181 16 [1,3,15,0,0,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step138941 : Forces 17 181 17 [1,3,0,15,0,9,0,8,0,10,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step138942 : Forces 17 181 17 [1,3,16,15,0,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step138943 : Forces 17 181 17 [1,3,0,15,16,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac735464c4a0b94730839441c834618830c2),(715,p 0x4a521ce70e18c4)] ?_
  decide +kernel

theorem step138944 : Forces 17 181 17 [1,3,0,15,0,9,16,8,0,10,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138945 : Forces 17 181 17 [1,3,0,15,0,9,0,8,16,10,14,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step138946 : Forces 17 181 17 [1,3,0,15,0,9,0,8,0,10,14,12,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98941728e626394834618830c2),(4,p 0xc96941728e622394834618830c2),(12,p 0xc96941524e622394834518828c2),(8,p 0xb94941320e61e294824418820c2),(4,p 0x5252447398314a1c318818c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step109992 : Forces 17 181 16 [1,3,0,15,0,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138942⟩, True.intro⟩, step138943⟩, True.intro⟩, step138944⟩, True.intro⟩, step138945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109993 : Forces 17 181 16 [1,3,0,0,15,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step109994 : Forces 17 181 16 [1,3,0,0,0,9,15,8,0,10,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138947 : Forces 17 181 17 [1,3,0,0,0,9,0,8,15,10,14,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa2e51cc4cf34618830c2),(4,p 0x8506b0835635aa2e51cc44f34618830c2),(12,p 0x8506b0735635aa2a49cc44f34518828c2),(8,p 0x2135ac2641cc3cb24418820c2),(4,p 0x35ad2239cc3491c318818c2),(2,p 0xd6b439ce2c91c318818c2)] ?_
  decide +kernel

theorem step138948 : Forces 17 181 17 [1,3,16,0,0,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine priced 10002 [(606,p 0x42835841ab1cd51728e62278c41862083102),(152,p 0x109cd61320e61a58841842082102),(303,p 0x1cd6911ce61a2108),(1060,p 0x1ce7162108)] ?_
  decide +kernel

theorem step162745 : Forces 17 181 18 [1,3,0,16,0,9,0,8,15,10,14,12,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51728e626394834618830c2),(4,p 0x42835841ab1ad51728e622394834618830c2),(12,p 0x42835839ab1ad51524e622394834518828c2),(8,p 0x109ad61320e61e294824418820c2),(4,p 0x6b5a447398314a1c318818c2),(2,p 0x1ad68739c294a1c318818c2)] ?_
  decide +kernel

theorem step162746 : Forces 17 181 18 [1,3,17,16,0,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step162747 : Forces 17 181 18 [1,3,0,16,17,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162748 : Forces 17 181 18 [1,3,0,16,0,9,17,8,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step162749 : Forces 17 181 18 [1,3,0,16,0,9,0,8,15,10,14,12,17,6,5,2] [] Required := by
  refine collision 7 9 12 14 23 ?_
  decide +kernel

theorem step138949 : Forces 17 181 17 [1,3,0,16,0,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step162745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162746⟩, True.intro⟩, step162747⟩, True.intro⟩, step162748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138950 : Forces 17 181 17 [1,3,0,0,16,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step138951 : Forces 17 181 17 [1,3,0,0,0,9,16,8,15,10,14,12,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138952 : Forces 17 181 17 [1,3,0,0,0,9,0,8,15,10,14,12,16,6,5,2] [] Required := by
  refine collision 8 11 11 15 39 ?_
  decide +kernel

theorem step109995 : Forces 17 181 16 [1,3,0,0,0,9,0,8,15,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step138947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138948⟩, step138949⟩, step138950⟩, True.intro⟩, step138951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109996 : Forces 17 181 16 [1,3,0,0,0,9,0,8,0,10,14,12,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88616 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,14,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step109990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109991⟩, step109992⟩, step109993⟩, True.intro⟩, step109994⟩, True.intro⟩, step109995⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88617 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,0,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51931282e51cc4cf34618830c2),(4,p 0x109ab5192d282e51cc44f34618830c2),(12,p 0xe9ab5192d282a49cc44f34518828c2),(8,p 0xc98b51729282641cc3cb24418820c2),(4,p 0x325ad429292239cc3491c318818c2),(2,p 0x16b5894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step71455 : Forces 17 181 14 [1,3,0,0,0,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step88610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88611⟩, step88612⟩, step88613⟩, True.intro⟩, step88614⟩, True.intro⟩, step88615⟩, True.intro⟩, step88616⟩, True.intro⟩, step88617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52836 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,0,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71455
  decide +kernel

theorem step52837 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,0,0,12,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x4309ab5192d282a51cc4cf34618830c2),(2,p 0x3ac96b51729282641cc3cd24418820c2),(3,p 0x3ac96b51525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step52838 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282e51cc4cf34618830c2),(4,p 0x10c283166d92d282e51cc44f34618830c2),(12,p 0x10c273166d92d282a49cc44f34518828c2),(8,p 0x10b6631665729282641cc3cb24418820c2),(4,p 0x36c98c59729292239cc3491c318818c2),(2,p 0x3663185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52839 : Forces 17 181 13 [1,3,12,0,0,9,0,8,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step52840 : Forces 17 181 13 [1,3,0,12,0,9,0,8,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 10005 [(583,p 0x861418b36c98941728e622414834618830c2),(97,p 0x85d318b32b94941320e61e314824418820c2),(97,p 0x85d318b32b94941320e61a314824418820c2),(97,p 0x85b318b32b94941320e61a314824418820c2),(194,p 0x859318b2ea92941120e61a294824418820c2),(97,p 0xc630a92948739c18c6)] ?_
  decide +kernel

theorem step52841 : Forces 17 181 13 [1,3,0,0,12,9,0,8,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x861418b3ac98941728e612729134618830c2),(334,p 0x861418b36c96941728e612729134618830c2),(333,p 0x3a63185d325280e73891c318818c2),(333,p 0xd98c61525290e73891c318818c2),(334,p 0x5294)] ?_
  decide +kernel

theorem step52842 : Forces 17 181 13 [1,3,0,0,0,9,12,8,0,0,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x861418b3ac98940b49c524c4d134618830c2),(416,p 0x42e98c5995ca4a04a4e3cd24418820c2),(834,p 0x1d64c62cba64a503491c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step52843 : Forces 17 181 13 [1,3,0,0,0,9,0,8,12,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(635,p 0x861418b36629231482e51cc4cf34618830c2),(317,p 0x85b318b2e5a9229482641cc34b24418820c2),(159,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step88618 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88619 : Forces 17 181 15 [1,3,14,0,0,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step109997 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step109998 : Forces 17 181 16 [1,3,15,14,0,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step109999 : Forces 17 181 16 [1,3,0,14,15,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step138953 : Forces 17 181 17 [1,3,0,14,0,9,15,8,0,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step138954 : Forces 17 181 17 [1,3,16,14,0,9,15,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step138955 : Forces 17 181 17 [1,3,0,14,16,9,15,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x861418b1ac519312816938a4984a4a34618830c2),(445,p 0x430a0c58d628c96940b49c524c34618830c2),(222,p 0x216cc62c63145ca4a04a4e24418820c2),(222,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step138956 : Forces 17 181 17 [1,3,0,14,0,9,15,8,16,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step162750 : Forces 17 181 18 [1,3,0,14,0,9,15,8,0,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step174100 : Forces 17 181 19 [1,3,17,14,0,9,15,8,0,12,10,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step174101 : Forces 17 181 19 [1,3,17,14,18,9,15,8,0,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 8 32 ?_
  decide +kernel

theorem step174102 : Forces 17 181 19 [1,3,17,14,0,9,15,8,18,12,10,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174103 : Forces 17 181 19 [1,3,17,14,0,9,15,8,0,12,10,16,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step162751 : Forces 17 181 18 [1,3,17,14,0,9,15,8,0,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162752 : Forces 17 181 18 [1,3,0,14,17,9,15,8,0,12,10,16,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162753 : Forces 17 181 18 [1,3,0,14,0,9,15,8,17,12,10,16,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x8506b0835639aa26414834618830c2),(416,p 0x2135ac1e314824418820c2),(417,p 0x2135ac1e294824418820c2)] ?_
  decide +kernel

theorem step162754 : Forces 17 181 18 [1,3,0,14,0,9,15,8,0,12,10,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138957 : Forces 17 181 17 [1,3,0,14,0,9,15,8,0,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162751⟩, True.intro⟩, step162752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162753⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138958 : Forces 17 181 17 [1,3,0,14,0,9,15,8,0,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110000 : Forces 17 181 16 [1,3,0,14,0,9,15,8,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138954⟩, True.intro⟩, step138955⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138956⟩, True.intro⟩, True.intro⟩, step138957⟩, step138958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110001 : Forces 17 181 16 [1,3,0,14,0,9,0,8,15,12,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2185062c7314318918c4172ce626414834618830c2),(152,p 0x2185062c6b14318918c41728e626414834618830c2),(151,p 0x85b318b18c51320e61e314824418820c2),(606,p 0x85b318b18c51120e61a314824418820c2)] ?_
  decide +kernel

theorem step138959 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,12,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step138960 : Forces 17 181 17 [1,3,16,14,0,9,0,8,0,12,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(526,p 0x10a0d6106ac735464c4a0b94731120a40c51862883142),(263,p 0x84d6b0b94941120e61a2948),(264,p 0x84d6b0a92941120e61a2948),(1052,p 0x12948739c294a)] ?_
  decide +kernel

theorem step138961 : Forces 17 181 17 [1,3,0,14,16,9,0,8,0,12,10,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step138962 : Forces 17 181 17 [1,3,0,14,0,9,16,8,0,12,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step138963 : Forces 17 181 17 [1,3,0,14,0,9,0,8,16,12,10,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42835841ab1cd51728e626414834618830c2),(833,p 0x109ad61320e61a314824418820c2)] ?_
  decide +kernel

theorem step138964 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,12,10,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step110002 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138960⟩, True.intro⟩, step138961⟩, True.intro⟩, step138962⟩, True.intro⟩, step138963⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110003 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,12,10,0,15,6,5,2] [] Required := by
  refine priced 6 [(1,p 0xf98c58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step88620 : Forces 17 181 15 [1,3,0,14,0,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109998⟩, True.intro⟩, step109999⟩, True.intro⟩, step110000⟩, True.intro⟩, step110001⟩, True.intro⟩, True.intro⟩, step110002⟩, step110003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110004 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110005 : Forces 17 181 16 [1,3,15,0,14,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110006 : Forces 17 181 16 [1,3,0,15,14,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step110007 : Forces 17 181 16 [1,3,0,0,14,9,15,8,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step110008 : Forces 17 181 16 [1,3,0,0,14,9,0,8,15,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step110009 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,12,10,15,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x2141ac20d58e6a8c98941728e612729134618830c2)] ?_
  decide +kernel

theorem step110010 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,12,10,0,15,6,5,2] [] Required := by
  refine priced 10003 [(494,p 0x10a0c58e628c98941728e612729134618830c2),(247,p 0x109ac58c628b96941520e610728d2c518828c2),(247,p 0x63185494a088e730b1c318818c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step88621 : Forces 17 181 15 [1,3,0,0,14,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110005⟩, step110006⟩, True.intro⟩, True.intro⟩, step110007⟩, True.intro⟩, step110008⟩, True.intro⟩, True.intro⟩, step110009⟩, step110010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88622 : Forces 17 181 15 [1,3,0,0,0,9,14,8,0,12,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step88623 : Forces 17 181 15 [1,3,0,0,0,9,0,8,14,12,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step88624 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,12,10,14,0,6,5,2] [] Required := by
  refine priced 10002 [(629,p 0x42835841ab1cd51931282e51cc45134618830c2),(126,p 0x109ad61729282641cc34b24418820c2),(251,p 0x1cd69525282239cc3491c318818c2),(63,p 0x6b5a25292239cc2c91c318818c2),(252,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88625 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,12,10,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x21418b1cc5192d282e51cc44f34618830c2),(666,p 0x18c61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step71456 : Forces 17 181 14 [1,3,0,0,0,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88619⟩, step88620⟩, step88621⟩, True.intro⟩, step88622⟩, True.intro⟩, step88623⟩, True.intro⟩, True.intro⟩, step88624⟩, step88625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52844 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71456
  decide +kernel

theorem step52845 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,0,10,12,0,6,5,2] [] Required := by
  refine priced 10001 [(118,p 0x8506b0835675931282e51cc4d134618830c2),(117,p 0x8506b0835675931282e51cc45134618830c2),(118,p 0x8506b0835675931282e51cc44f34618830c2),(353,p 0x8506b083566d931282a51cc44f34618830c2),(235,p 0x6b5a5d325282239cc2c91c318818c2),(235,p 0x6b5a55325282239cc2c91c318818c2),(118,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step52846 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,0,10,0,12,6,5,2] [] Required := by
  refine priced 10000 [(401,p 0x4283167592d282e51cc4d134618830c2),(28,p 0x4283167592d282a49cc44f34618830c2),(85,p 0x4283166d92d282a49cc44f34618830c2),(28,p 0x4283166d92d282a49cc3cd24418820c2),(317,p 0x3a63165d729282241cc34d24418820c2),(11,p 0x3a63165d525282239cc34b1c318818c2),(249,p 0x3663165d525282239cc34b1c318818c2),(67,p 0x3663165d525282239cc2c91c318818c2),(260,p 0x63185d525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step28750 : Forces 17 181 12 [1,3,0,0,0,9,0,8,0,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52838 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52839⟩, step52840⟩, step52841⟩, True.intro⟩, step52842⟩, True.intro⟩, step52843⟩, step52844⟩, True.intro⟩, step52845⟩, step52846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11810 : Forces 17 181 11 [1,3,0,0,0,9,0,8,0,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28750
  decide +kernel

end Pure17L181

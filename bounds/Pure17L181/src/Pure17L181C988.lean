import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88594 : Forces 17 181 15 [1,3,0,0,12,9,0,8,0,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step88595 : Forces 17 181 15 [1,3,14,0,12,9,0,8,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step88596 : Forces 17 181 15 [1,3,0,14,12,9,0,8,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 42 [(2,p 0x430c26ad464c4a0a94730939441c834618830c2),(1,p 0x430ba62d464b4a0a92730839439c834618830c2),(1,p 0x216d9316a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step88597 : Forces 17 181 15 [1,3,0,0,12,9,14,8,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(417,p 0x430c272d464c4a05a4e292612929134618830c2),(416,p 0x2185b316a2e5a50292712930d2c518828c2),(417,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step88598 : Forces 17 181 15 [1,3,0,0,12,9,0,8,14,10,0,0,0,6,5,2] [] Required := by
  refine priced 99 [(5,p 0x430c272d4316918b41728e612729134618830c2),(2,p 0x430b662d42d6916b41524e610728d2c518828c2),(1,p 0x216d92d6a16b49320e60e728d24418820c2),(1,p 0x1d6572d6a0e73891c318818c2),(4,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step109927 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step109928 : Forces 17 181 16 [1,3,15,0,12,9,0,8,0,10,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step109929 : Forces 17 181 16 [1,3,0,15,12,9,0,8,0,10,14,0,0,6,5,2] [] Required := by
  refine priced 42 [(2,p 0x2185062c6b1464c4a0a94730939441c834618830c2),(1,p 0x2184e62c631464b4a0a92730839439c834618830c2),(1,p 0x10b66316318a2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step109930 : Forces 17 181 16 [1,3,0,0,12,9,15,8,0,10,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step109931 : Forces 17 181 16 [1,3,0,0,12,9,0,8,15,10,14,0,0,6,5,2] [] Required := by
  refine priced 10005 [(586,p 0x2185062c7314318918c41728e612729134618830c2),(180,p 0x42d98c59120e60e728d24418820c2),(45,p 0x2164c62c88e730b1c318818c2),(45,p 0x84c63088e730b1c318818c2),(45,p 0x6cc63088e73091c318818c2),(495,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step109932 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step109933 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,14,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step88599 : Forces 17 181 15 [1,3,0,0,12,9,0,8,0,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109928⟩, step109929⟩, True.intro⟩, True.intro⟩, step109930⟩, True.intro⟩, step109931⟩, True.intro⟩, True.intro⟩, step109932⟩, step109933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109934 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step109935 : Forces 17 181 16 [1,3,15,0,12,9,0,8,0,10,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step109936 : Forces 17 181 16 [1,3,0,15,12,9,0,8,0,10,0,14,0,6,5,2] [] Required := by
  refine priced 9996 [(161,p 0x2141ac426ad464c4a0b94730939441c83c618830c2),(162,p 0x2141ac426ad464c4a0a94730939441c83c618830c2),(161,p 0x2141ac426ad464c4a0a94730939441c834618830c2),(161,p 0x2141ac426ad464c4a0a92730839439c834618830c2),(161,p 0x2141ac3a62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step109937 : Forces 17 181 16 [1,3,0,0,12,9,15,8,0,10,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(523,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(131,p 0x10a0d61b316a2e5a50292712930f2c518828c2),(130,p 0x84f6b0c98b517292812938d24418820c2),(131,p 0x1ad68b5ac99294091c318818c2),(458,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step109938 : Forces 17 181 16 [1,3,0,0,12,9,0,8,15,10,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(513,p 0x2141ac4272d4316918b41728e612729134618830c2),(256,p 0x2141ac3662d42d6916b41524e610728d2c518828c2),(513,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step109939 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step109940 : Forces 17 181 16 [1,3,0,0,12,9,0,8,0,10,0,14,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step88600 : Forces 17 181 15 [1,3,0,0,12,9,0,8,0,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109935⟩, step109936⟩, True.intro⟩, True.intro⟩, step109937⟩, True.intro⟩, step109938⟩, True.intro⟩, step109939⟩, True.intro⟩, step109940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88601 : Forces 17 181 15 [1,3,0,0,12,9,0,8,0,10,0,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2174d5a8c96941524e610728f34518828c2),(1,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71453 : Forces 17 181 14 [1,3,0,0,12,9,0,8,0,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88595⟩, step88596⟩, True.intro⟩, True.intro⟩, step88597⟩, True.intro⟩, step88598⟩, True.intro⟩, step88599⟩, step88600⟩, step88601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52832 : Forces 17 181 13 [1,3,0,0,12,9,0,8,0,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71453
  decide +kernel

theorem step52833 : Forces 17 181 13 [1,3,0,0,0,9,12,8,0,10,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(413,p 0x86184e5a8c98940b49c524c4d134618830c2),(110,p 0x42eb262d45ca4a04a4e3cd24418820c2),(386,p 0x42eb262d454a4a04a4e3cd24418820c2),(110,p 0x42db262d454a4a04a4e3cd24418820c2),(303,p 0x1d6592d6a2a4a503491c318818c2),(83,p 0x6d95cb5a84a522c91c318818c2),(83,p 0x64b5ac4a522c91c318818c2),(110,p 0x64b5ac2108)] ?_
  decide +kernel

theorem step52834 : Forces 17 181 13 [1,3,0,0,0,9,0,8,12,10,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x86184d5a862d231682e51cc4cf34618830c2),(667,p 0x42eb262d42d692641cc3cd24418820c2),(222,p 0x6d95cb5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step88602 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88603 : Forces 17 181 15 [1,3,14,0,0,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step109941 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step109942 : Forces 17 181 16 [1,3,15,14,0,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step109943 : Forces 17 181 16 [1,3,0,14,15,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step109944 : Forces 17 181 16 [1,3,0,14,0,9,15,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a05a4e292622414834618830c2),(625,p 0x10b66316318a2e525025271e314824418820c2),(208,p 0x85b318b18c51529281e314824418820c2)] ?_
  decide +kernel

theorem step109945 : Forces 17 181 16 [1,3,0,14,0,9,0,8,15,10,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2185062c7314318918c4172ce626414834618830c2),(152,p 0x2185062c6b14318918c41728e626414834618830c2),(151,p 0x85b318b18c51320e61e314824418820c2),(606,p 0x85b318b18c51120e61a314824418820c2)] ?_
  decide +kernel

theorem step138899 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,10,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step138900 : Forces 17 181 17 [1,3,16,14,0,9,0,8,0,10,12,15,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step138901 : Forces 17 181 17 [1,3,0,14,16,9,0,8,0,10,12,15,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac735464c4a0b94730839441c834618830c2),(715,p 0x4a521ce70e18c4)] ?_
  decide +kernel

theorem step162725 : Forces 17 181 18 [1,3,0,14,0,9,16,8,0,10,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step174096 : Forces 17 181 19 [1,3,17,14,0,9,16,8,0,10,12,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa3262502d271493131ca40c51862883142),(4,p 0x8506b0835635aa325a502d271493111ca40c51862883142),(12,p 0x8506b0735635aa325a5029271293111ca40c51852882942),(8,p 0x2135ac2e525025271e2948),(4,p 0x1ad68a4a4314a),(2,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step174097 : Forces 17 181 19 [1,3,17,14,18,9,16,8,0,10,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 27 ?_
  decide +kernel

theorem step174098 : Forces 17 181 19 [1,3,17,14,0,9,16,8,18,10,12,15,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x2135ac1e3148)] ?_
  decide +kernel

theorem step174099 : Forces 17 181 19 [1,3,17,14,0,9,16,8,0,10,12,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step162726 : Forces 17 181 18 [1,3,17,14,0,9,16,8,0,10,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162727 : Forces 17 181 18 [1,3,0,14,17,9,16,8,0,10,12,15,0,6,5,2] [] Required := by
  refine priced 10000 [(526,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(527,p 0x426b585ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step162728 : Forces 17 181 18 [1,3,0,14,0,9,16,8,17,10,12,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step162729 : Forces 17 181 18 [1,3,0,14,0,9,16,8,0,10,12,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step138902 : Forces 17 181 17 [1,3,0,14,0,9,16,8,0,10,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162726⟩, True.intro⟩, step162727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138903 : Forces 17 181 17 [1,3,0,14,0,9,0,8,16,10,12,15,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x42835841ab1cd51728e626414834618830c2),(833,p 0x109ad61320e61a314824418820c2)] ?_
  decide +kernel

theorem step138904 : Forces 17 181 17 [1,3,0,14,0,9,0,8,0,10,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step109946 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138900⟩, True.intro⟩, step138901⟩, True.intro⟩, step138902⟩, True.intro⟩, step138903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109947 : Forces 17 181 16 [1,3,0,14,0,9,0,8,0,10,12,0,15,6,5,2] [] Required := by
  refine priced 6 [(1,p 0xf98c58c628b94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step88604 : Forces 17 181 15 [1,3,0,14,0,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109942⟩, True.intro⟩, step109943⟩, True.intro⟩, step109944⟩, True.intro⟩, step109945⟩, True.intro⟩, True.intro⟩, step109946⟩, step109947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109948 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step109949 : Forces 17 181 16 [1,3,15,0,14,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step109950 : Forces 17 181 16 [1,3,0,15,14,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step109951 : Forces 17 181 16 [1,3,0,0,14,9,15,8,0,10,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step109952 : Forces 17 181 16 [1,3,0,0,14,9,0,8,15,10,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step109953 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,12,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step109954 : Forces 17 181 16 [1,3,0,0,14,9,0,8,0,10,12,0,15,6,5,2] [] Required := by
  refine priced 10003 [(494,p 0x10a0c58e628c98941728e612729134618830c2),(247,p 0x109ac58c628b96941520e610728d2c518828c2),(247,p 0x63185494a088e730b1c318818c2),(370,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step88605 : Forces 17 181 15 [1,3,0,0,14,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109949⟩, step109950⟩, True.intro⟩, True.intro⟩, step109951⟩, True.intro⟩, step109952⟩, True.intro⟩, True.intro⟩, step109953⟩, step109954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88606 : Forces 17 181 15 [1,3,0,0,0,9,14,8,0,10,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step88607 : Forces 17 181 15 [1,3,0,0,0,9,0,8,14,10,12,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step109955 : Forces 17 181 16 [1,3,0,0,0,9,0,8,0,10,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step109956 : Forces 17 181 16 [1,3,15,0,0,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step138905 : Forces 17 181 17 [1,3,0,15,0,9,0,8,0,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step138906 : Forces 17 181 17 [1,3,16,15,0,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 5 [(1,p 0x84d6b0a94941120e61a2948),(1,p 0x12948739c294a)] ?_
  decide +kernel

theorem step138907 : Forces 17 181 17 [1,3,0,15,16,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x10a0d6106ac735464c4a0b94730839441c834618830c2),(715,p 0x4a521ce70e18c4)] ?_
  decide +kernel

theorem step162730 : Forces 17 181 18 [1,3,0,15,0,9,16,8,0,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162731 : Forces 17 181 18 [1,3,17,15,0,9,16,8,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step162732 : Forces 17 181 18 [1,3,0,15,17,9,16,8,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162733 : Forces 17 181 18 [1,3,0,15,0,9,16,8,17,10,12,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step162734 : Forces 17 181 18 [1,3,0,15,0,9,16,8,0,10,12,14,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step138908 : Forces 17 181 17 [1,3,0,15,0,9,16,8,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162731⟩, True.intro⟩, step162732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162733⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138909 : Forces 17 181 17 [1,3,0,15,0,9,0,8,16,10,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step138910 : Forces 17 181 17 [1,3,0,15,0,9,0,8,0,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step109957 : Forces 17 181 16 [1,3,0,15,0,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138906⟩, True.intro⟩, step138907⟩, True.intro⟩, step138908⟩, True.intro⟩, step138909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109958 : Forces 17 181 16 [1,3,0,0,15,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x2141ac20d58e6a8c98941728e612729134618830c2)] ?_
  decide +kernel

theorem step138911 : Forces 17 181 17 [1,3,0,0,0,9,15,8,0,10,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step138912 : Forces 17 181 17 [1,3,16,0,0,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step162735 : Forces 17 181 18 [1,3,0,16,0,9,15,8,0,10,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step162736 : Forces 17 181 18 [1,3,17,16,0,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step162737 : Forces 17 181 18 [1,3,0,16,17,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step162738 : Forces 17 181 18 [1,3,0,16,0,9,15,8,17,10,12,14,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x8506b0835641aa26414834618830c2),(953,p 0xe6b4314a1c318818c2),(476,p 0xd6b4314a1c318818c2)] ?_
  decide +kernel

theorem step162739 : Forces 17 181 18 [1,3,0,16,0,9,15,8,0,10,12,14,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step138913 : Forces 17 181 17 [1,3,0,16,0,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step162735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162736⟩, True.intro⟩, step162737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138914 : Forces 17 181 17 [1,3,0,0,16,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x35ad1294891c318818c2)] ?_
  decide +kernel

theorem step138915 : Forces 17 181 17 [1,3,0,0,0,9,15,8,16,10,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step138916 : Forces 17 181 17 [1,3,0,0,0,9,15,8,0,10,12,14,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step109959 : Forces 17 181 16 [1,3,0,0,0,9,15,8,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138912⟩, step138913⟩, step138914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109960 : Forces 17 181 16 [1,3,0,0,0,9,0,8,15,10,12,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x8506b0835639aa2e51cc44f34618830c2),(666,p 0x35ad2239cc3491c318818c2)] ?_
  decide +kernel

theorem step109961 : Forces 17 181 16 [1,3,0,0,0,9,0,8,0,10,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step88608 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109956⟩, step109957⟩, step109958⟩, True.intro⟩, step109959⟩, True.intro⟩, step109960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88609 : Forces 17 181 15 [1,3,0,0,0,9,0,8,0,10,12,0,14,6,5,2] [] Required := by
  refine priced 9999 [(333,p 0x21418b20c51b31282e51cc4d134618830c2),(334,p 0xe98c59729282241cc34d24418820c2),(333,p 0xc98c59529282239cc34b1c318818c2),(1000,p 0x32631629292239cc3491c318818c2)] ?_
  decide +kernel

theorem step71454 : Forces 17 181 14 [1,3,0,0,0,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88603⟩, step88604⟩, step88605⟩, True.intro⟩, step88606⟩, True.intro⟩, step88607⟩, True.intro⟩, True.intro⟩, step88608⟩, step88609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52835 : Forces 17 181 13 [1,3,0,0,0,9,0,8,0,10,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71454
  decide +kernel

end Pure17L181

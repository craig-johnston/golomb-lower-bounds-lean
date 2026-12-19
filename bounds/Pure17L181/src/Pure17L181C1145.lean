import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step91098 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,13,12,0,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c58d628c98941728e62678c41862083102),(4,p 0x10c30a0c58d628c96941728e62278c41862083102),(12,p 0x10c309cc58d628c96941524e62278c41852082902),(8,p 0x10c2d98c58c628b94941320e61e58841842082102),(4,p 0x216d9318b1494911ce61a2108),(2,p 0x216cc6304a521ce7162108)] ?_
  decide +kernel

theorem step91099 : Forces 17 181 15 [1,6,4,14,0,8,0,9,0,13,12,0,0,0,3,2] [] Required := by
  refine collision 0 4 9 11 25 ?_
  decide +kernel

theorem step91100 : Forces 17 181 15 [1,6,4,0,14,8,0,9,0,13,12,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x86185062c6b1464c4a0b94730939478c41862083102),(1,p 0x86184d62c6b145cb4a0a92730839468c41862083102),(2,p 0x3ed98c6094a439ce)] ?_
  decide +kernel

theorem step115079 : Forces 17 181 16 [1,6,4,0,0,8,14,9,0,13,12,0,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b1464c4a05a4e29262678c41862083102),(4,p 0x86185062c6b1464b4a05a4e29262278c41862083102),(12,p 0x86184e62c6b1464b4a0524e25262278c41852082902),(8,p 0x430b66316318a2e525025271e58841842082102),(4,p 0x42db2631629291a2108),(2,p 0x10b663182529162108)] ?_
  decide +kernel

theorem step115080 : Forces 17 181 16 [1,6,4,15,0,8,14,9,0,13,12,0,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step115081 : Forces 17 181 16 [1,6,4,0,15,8,14,9,0,13,12,0,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step115082 : Forces 17 181 16 [1,6,4,0,0,8,14,9,15,13,12,0,0,0,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x216db318b1a48841842082102),(1666,p 0x216cc6306922106),(3334,p 0x6cc630294a)] ?_
  decide +kernel

theorem step115083 : Forces 17 181 16 [1,6,4,0,0,8,14,9,0,13,12,15,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x430a0d6106ac6b5464c4a05a4e29262678e41862083102),(1,p 0x42e9ad61525281a48841842082102),(1,p 0x426b5a4c94a06922106),(1,p 0xe9ad6894a4294a)] ?_
  decide +kernel

theorem step146009 : Forces 17 181 17 [1,6,4,0,0,8,14,9,0,13,12,0,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146010 : Forces 17 181 17 [1,6,4,16,0,8,14,9,0,13,12,0,15,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146011 : Forces 17 181 17 [1,6,4,0,16,8,14,9,0,13,12,0,15,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e6a1358b1ac5172d2814938949868c41862083102),(2500,p 0x1ce70c6304a52)] ?_
  decide +kernel

theorem step146012 : Forces 17 181 17 [1,6,4,0,0,8,14,9,16,13,12,0,15,0,3,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step146013 : Forces 17 181 17 [1,6,4,0,0,8,14,9,0,13,12,16,15,0,3,2] [] Required := by
  refine collision 5 8 11 13 31 ?_
  decide +kernel

theorem step146014 : Forces 17 181 17 [1,6,4,0,0,8,14,9,0,13,12,0,15,16,3,2] [] Required := by
  refine collision 5 8 12 14 31 ?_
  decide +kernel

theorem step115084 : Forces 17 181 16 [1,6,4,0,0,8,14,9,0,13,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step146009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146010⟩, step146011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146012⟩, True.intro⟩, True.intro⟩, step146013⟩, True.intro⟩, step146014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115085 : Forces 17 181 16 [1,6,4,0,0,8,14,9,0,13,12,0,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step91101 : Forces 17 181 15 [1,6,4,0,0,8,14,9,0,13,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step115079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115080⟩, step115081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115082⟩, True.intro⟩, True.intro⟩, step115083⟩, step115084⟩, step115085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115086 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,13,12,0,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b14318918c41728e62678c41862083102),(4,p 0x430c28316358a18c49728e62278c41862083102),(12,p 0x430c27316358a18c49524e62278c41852082902),(8,p 0x2185b318b18c51320e61e58841842082102),(4,p 0x10b6c98c5911ce61a2108),(2,p 0x10b663181ce7162108)] ?_
  decide +kernel

theorem step115087 : Forces 17 181 16 [1,6,4,15,0,8,0,9,14,13,12,0,0,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step115088 : Forces 17 181 16 [1,6,4,0,15,8,0,9,14,13,12,0,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step115089 : Forces 17 181 16 [1,6,4,0,0,8,15,9,14,13,12,0,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step115090 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,13,12,15,0,0,3,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step146015 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,13,12,0,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step146016 : Forces 17 181 17 [1,6,4,16,0,8,0,9,14,13,12,0,15,0,3,2] [] Required := by
  refine collision 0 4 8 10 27 ?_
  decide +kernel

theorem step146017 : Forces 17 181 17 [1,6,4,0,16,8,0,9,14,13,12,0,15,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0e6a1358b1ac50c624a92730839468c41862083102),(385,p 0x41ce18c6111ce6122106),(1923,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step146018 : Forces 17 181 17 [1,6,4,0,0,8,16,9,14,13,12,0,15,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step168195 : Forces 17 181 18 [1,6,4,0,0,8,0,9,14,13,12,16,15,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step168196 : Forces 17 181 18 [1,6,4,17,0,8,0,9,14,13,12,16,15,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168197 : Forces 17 181 18 [1,6,4,0,17,8,0,9,14,13,12,16,15,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168198 : Forces 17 181 18 [1,6,4,0,0,8,17,9,14,13,12,16,15,0,3,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step168199 : Forces 17 181 18 [1,6,4,0,0,8,0,9,14,13,12,16,15,17,3,2] [] Required := by
  refine collision 7 11 11 14 48 ?_
  decide +kernel

theorem step146019 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,13,12,16,15,0,3,2] [] Required := by
  refine splitGap ?_ step168195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168196⟩, step168197⟩, True.intro⟩, step168198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146020 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,13,12,0,15,16,3,2] [] Required := by
  refine collision 7 10 12 16 36 ?_
  decide +kernel

theorem step115091 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,13,12,0,15,0,3,2] [] Required := by
  refine splitGap ?_ step146015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146016⟩, step146017⟩, True.intro⟩, step146018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146019⟩, True.intro⟩, step146020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115092 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,13,12,0,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0x3663181ce7162108)] ?_
  decide +kernel

theorem step91102 : Forces 17 181 15 [1,6,4,0,0,8,0,9,14,13,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step115086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115087⟩, step115088⟩, True.intro⟩, step115089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115090⟩, step115091⟩, step115092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115093 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,14,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step115094 : Forces 17 181 16 [1,6,4,15,0,8,0,9,0,13,12,14,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 26 ?_
  decide +kernel

theorem step115095 : Forces 17 181 16 [1,6,4,0,15,8,0,9,0,13,12,14,0,0,3,2] [] Required := by
  refine priced 9998 [(204,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(612,p 0x430a0d60d6ac6b5464b4a0a92730839468c41862083102),(1021,p 0xf9ad6894a439ce)] ?_
  decide +kernel

theorem step146021 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,14,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(4,p 0x430a0d6106ac6b5464b4a05a4e29262278c41862083102),(12,p 0x430a0d60e6ac6b5464b4a0524e25262278c41852082902),(8,p 0x86135ac2e525025271e58841842082102),(4,p 0x426b5a29291a2108),(2,p 0x426b5a2529162108)] ?_
  decide +kernel

theorem step146022 : Forces 17 181 17 [1,6,4,16,0,8,15,9,0,13,12,14,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step146023 : Forces 17 181 17 [1,6,4,0,16,8,15,9,0,13,12,14,0,0,3,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step146024 : Forces 17 181 17 [1,6,4,0,0,8,15,9,16,13,12,14,0,0,3,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step168200 : Forces 17 181 18 [1,6,4,0,0,8,15,9,0,13,12,14,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168201 : Forces 17 181 18 [1,6,4,17,0,8,15,9,0,13,12,14,16,0,3,2] [] Required := by
  refine priced 9997 [(769,p 0x850734839839cb325a5029271293111ca40c51852882942),(769,p 0x839c5494a0314a)] ?_
  decide +kernel

theorem step168202 : Forces 17 181 18 [1,6,4,0,17,8,15,9,0,13,12,14,16,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168203 : Forces 17 181 18 [1,6,4,0,0,8,15,9,17,13,12,14,16,0,3,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step168204 : Forces 17 181 18 [1,6,4,0,0,8,15,9,0,13,12,14,16,17,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step146025 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,14,16,0,3,2] [] Required := by
  refine splitGap ?_ step168200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168201⟩, step168202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146026 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,14,0,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xe9ad61525281a48841842082102),(1,p 0x1ad6894a4294a)] ?_
  decide +kernel

theorem step115096 : Forces 17 181 16 [1,6,4,0,0,8,15,9,0,13,12,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step146021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146022⟩, step146023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146025⟩, step146026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146027 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,14,0,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x10c2835841ab1ad51728e62678c41862083102),(4,p 0x10c2835841ab1ad51728e62278c41862083102),(12,p 0x10c2835839ab1ad51524e62278c41852082902),(8,p 0x4309ad61320e61e58841842082102),(4,p 0x109ad6911ce61a2108),(2,p 0x426b5a1ce7162108)] ?_
  decide +kernel

theorem step146028 : Forces 17 181 17 [1,6,4,16,0,8,0,9,15,13,12,14,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step146029 : Forces 17 181 17 [1,6,4,0,16,8,0,9,15,13,12,14,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step146030 : Forces 17 181 17 [1,6,4,0,0,8,16,9,15,13,12,14,0,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step168205 : Forces 17 181 18 [1,6,4,0,0,8,0,9,15,13,12,14,16,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59728e62678c41862083102),(4,p 0x42839a41cc20e59728e62278c41862083102),(12,p 0x42839a41cc1ce59524e62278c41852082902),(8,p 0x10a0e69320e61e58841842082102),(4,p 0x20e7111ce61a2108),(2,p 0x839c1ce7162108)] ?_
  decide +kernel

theorem step168206 : Forces 17 181 18 [1,6,4,17,0,8,0,9,15,13,12,14,16,0,3,2] [] Required := by
  refine collision 0 4 8 10 28 ?_
  decide +kernel

theorem step168207 : Forces 17 181 18 [1,6,4,0,17,8,0,9,15,13,12,14,16,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168208 : Forces 17 181 18 [1,6,4,0,0,8,17,9,15,13,12,14,16,0,3,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step168209 : Forces 17 181 18 [1,6,4,0,0,8,0,9,15,13,12,14,16,17,3,2] [] Required := by
  refine priced 16 [(1,p 0x1528e62268c41862083102),(2,p 0x4473986922106)] ?_
  decide +kernel

theorem step146031 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,14,16,0,3,2] [] Required := by
  refine splitGap ?_ step168205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168206⟩, step168207⟩, True.intro⟩, step168208⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146032 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,14,0,16,3,2] [] Required := by
  refine priced 10004 [(455,p 0x42835839ab1ad51524e62268c41862083102),(909,p 0xe9ad6111ce61a48841842082102),(454,p 0x6b5a4473986922106),(1818,p 0x1ad68739c294a)] ?_
  decide +kernel

theorem step115097 : Forces 17 181 16 [1,6,4,0,0,8,0,9,15,13,12,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step146027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146028⟩, step146029⟩, True.intro⟩, step146030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146031⟩, step146032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146033 : Forces 17 181 17 [1,6,4,0,0,8,0,9,0,13,12,14,15,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step146034 : Forces 17 181 17 [1,6,4,16,0,8,0,9,0,13,12,14,15,0,3,2] [] Required := by
  refine collision 1 4 10 12 26 ?_
  decide +kernel

theorem step146035 : Forces 17 181 17 [1,6,4,0,16,8,0,9,0,13,12,14,15,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a92730839468c41862083102),(1667,p 0x1ce7094a439ce)] ?_
  decide +kernel

theorem step146036 : Forces 17 181 17 [1,6,4,0,0,8,16,9,0,13,12,14,15,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step146037 : Forces 17 181 17 [1,6,4,0,0,8,0,9,16,13,12,14,15,0,3,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step146038 : Forces 17 181 17 [1,6,4,0,0,8,0,9,0,13,12,14,15,16,3,2] [] Required := by
  refine priced 10005 [(556,p 0xc96941524e62268c41862083102),(833,p 0xa92941120e61a48841842082102),(1667,p 0x12948739c294a)] ?_
  decide +kernel

theorem step115098 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,14,15,0,3,2] [] Required := by
  refine splitGap ?_ step146033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146034⟩, step146035⟩, True.intro⟩, step146036⟩, True.intro⟩, step146037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115099 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,14,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step91103 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,13,12,14,0,0,3,2] [] Required := by
  refine splitGap ?_ step115093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115094⟩, step115095⟩, True.intro⟩, step115096⟩, True.intro⟩, step115097⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115098⟩, step115099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115100 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,0,14,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step115101 : Forces 17 181 16 [1,6,4,15,0,8,0,9,0,13,12,0,14,0,3,2] [] Required := by
  refine collision 1 4 9 11 25 ?_
  decide +kernel

theorem step115102 : Forces 17 181 16 [1,6,4,0,15,8,0,9,0,13,12,0,14,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a84d62c6b145cb4a0a92730839468c41862083102),(2500,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step146039 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,0,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146040 : Forces 17 181 17 [1,6,4,16,0,8,15,9,0,13,12,0,14,0,3,2] [] Required := by
  refine priced 3 [(1,p 0x10738d98c59525281a2948)] ?_
  decide +kernel

theorem step146041 : Forces 17 181 17 [1,6,4,0,16,8,15,9,0,13,12,0,14,0,3,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step146042 : Forces 17 181 17 [1,6,4,0,0,8,15,9,16,13,12,0,14,0,3,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step168210 : Forces 17 181 18 [1,6,4,0,0,8,15,9,0,13,12,16,14,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e690730839664c4a05a4e29262678c41862083102),(4,p 0x10a0e690730839664b4a05a4e29262278c41862083102),(12,p 0x10a0e690730739664b4a0524e25262278c41852082902),(8,p 0x2141cd2e525025271e58841842082102),(4,p 0x839c29291a2108),(2,p 0x839c2529162108)] ?_
  decide +kernel

theorem step168211 : Forces 17 181 18 [1,6,4,17,0,8,15,9,0,13,12,16,14,0,3,2] [] Required := by
  refine collision 0 4 10 12 28 ?_
  decide +kernel

theorem step168212 : Forces 17 181 18 [1,6,4,0,17,8,15,9,0,13,12,16,14,0,3,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step168213 : Forces 17 181 18 [1,6,4,0,0,8,15,9,17,13,12,16,14,0,3,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step168214 : Forces 17 181 18 [1,6,4,0,0,8,15,9,0,13,12,16,14,17,3,2] [] Required := by
  refine priced 4 [(1,p 0x1525281a48841842082102),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step146043 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,16,14,0,3,2] [] Required := by
  refine splitGap ?_ step168210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168211⟩, step168212⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146044 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,13,12,0,14,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59525281a48841842082102),(1,p 0x18c6094a4294a)] ?_
  decide +kernel

theorem step115103 : Forces 17 181 16 [1,6,4,0,0,8,15,9,0,13,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step146039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146040⟩, step146041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146042⟩, True.intro⟩, True.intro⟩, step146043⟩, True.intro⟩, step146044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146045 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,0,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step146046 : Forces 17 181 17 [1,6,4,16,0,8,0,9,15,13,12,0,14,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x10a0e6a1418b1ac50c624b9473111ca40c51862883142),(666,p 0x41ce326316447398314a)] ?_
  decide +kernel

theorem step146047 : Forces 17 181 17 [1,6,4,0,16,8,0,9,15,13,12,0,14,0,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step146048 : Forces 17 181 17 [1,6,4,0,0,8,16,9,15,13,12,0,14,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step146049 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,16,14,0,3,2] [] Required := by
  refine collision 8 10 10 12 28 ?_
  decide +kernel

theorem step146050 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,13,12,0,14,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xd98c59120e61a48841842082102)] ?_
  decide +kernel

theorem step115104 : Forces 17 181 16 [1,6,4,0,0,8,0,9,15,13,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step146045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146046⟩, step146047⟩, True.intro⟩, step146048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146049⟩, True.intro⟩, step146050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146051 : Forces 17 181 17 [1,6,4,0,0,8,0,9,0,13,12,15,14,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cc98941728e62678c41862083102),(4,p 0x2141cd20e61072cc96941728e62278c41862083102),(12,p 0x2141cd20e60e72cc96941524e62278c41852082902),(8,p 0x850734b94941320e61e58841842082102),(4,p 0x41ce1494911ce61a2108),(2,p 0x107384a521ce7162108)] ?_
  decide +kernel

theorem step146052 : Forces 17 181 17 [1,6,4,16,0,8,0,9,0,13,12,15,14,0,3,2] [] Required := by
  refine collision 0 4 10 12 27 ?_
  decide +kernel

theorem step146053 : Forces 17 181 17 [1,6,4,0,16,8,0,9,0,13,12,15,14,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0e690730739664b4a0a92730839468c41862083102),(1667,p 0x1ce7094a439ce)] ?_
  decide +kernel

theorem step146054 : Forces 17 181 17 [1,6,4,0,0,8,16,9,0,13,12,15,14,0,3,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step146055 : Forces 17 181 17 [1,6,4,0,0,8,0,9,16,13,12,15,14,0,3,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step146056 : Forces 17 181 17 [1,6,4,0,0,8,0,9,0,13,12,15,14,16,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a48841842082102)] ?_
  decide +kernel

theorem step115105 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,15,14,0,3,2] [] Required := by
  refine splitGap ?_ step146051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146052⟩, step146053⟩, True.intro⟩, step146054⟩, True.intro⟩, step146055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115106 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,13,12,0,14,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step91104 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,13,12,0,14,0,3,2] [] Required := by
  refine splitGap ?_ step115100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115101⟩, step115102⟩, True.intro⟩, step115103⟩, True.intro⟩, step115104⟩, True.intro⟩, True.intro⟩, step115105⟩, True.intro⟩, step115106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91105 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,13,12,0,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step71833 : Forces 17 181 14 [1,6,4,0,0,8,0,9,0,13,12,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step91098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91099⟩, step91100⟩, True.intro⟩, step91101⟩, True.intro⟩, step91102⟩, True.intro⟩, True.intro⟩, step91103⟩, step91104⟩, step91105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91106 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,13,0,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10c2835841ab36c98941728e62678c41862083102),(4,p 0x10c2835841ab36c96941728e62278c41862083102),(12,p 0x10c2835839ab36c96941524e62278c41852082902),(8,p 0x86135ac32b94941320e61e58841842082102),(4,p 0x84d6b4b9494911ce61a2108),(2,p 0x2135ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step91107 : Forces 17 181 15 [1,6,4,14,0,8,0,9,0,0,12,13,0,0,3,2] [] Required := by
  refine collision 0 4 10 12 25 ?_
  decide +kernel

theorem step91108 : Forces 17 181 15 [1,6,4,0,14,8,0,9,0,0,12,13,0,0,3,2] [] Required := by
  refine priced 9998 [(268,p 0x86141ac20d59b64c4a0b94730939478e41862083102),(68,p 0x86141ac20d59b64c4a0b94730939478c41862083102),(268,p 0x86141ac20d59b64b4a0a94730939478c41862083102),(134,p 0x86141ac1cd59b64b4a0a92730839478c41862083102),(67,p 0x2135ad2e99294111ce6122106),(604,p 0x3e6b5a5494a439ce)] ?_
  decide +kernel

theorem step91109 : Forces 17 181 15 [1,6,4,0,0,8,14,9,0,0,12,13,0,0,3,2] [] Required := by
  refine priced 9997 [(95,p 0x86141ac20d59b64c4a05a4e29262678e41862083102),(381,p 0x86141ac20d59b64c4a05a4e29262678c41862083102),(95,p 0x86141ac20d59b64b4a0524e29262678c41862083102),(286,p 0x10ba6b585d525281a48841842082102),(667,p 0x42d9ad6174c94a06922106)] ?_
  decide +kernel

theorem step91110 : Forces 17 181 15 [1,6,4,0,0,8,0,9,14,0,12,13,0,0,3,2] [] Required := by
  refine priced 10004 [(492,p 0x86141ac20d59b314918a41728e62678c41862083102),(164,p 0x86141ac20d59b314918a41528e62268c41862083102),(328,p 0x2174d6b0b94a49120e61a48841842082102),(164,p 0x85b35ac2e52924473986922106),(163,p 0x1f35ad14a50739c294a)] ?_
  decide +kernel

theorem step115107 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,13,0,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d58d6a8c98941728e62678c41862083102),(4,p 0x86141ac20d58d6a8c96941728e62278c41862083102),(12,p 0x86141ac1cd58d6a8c96941524e62278c41852082902),(8,p 0x2184d6b0b94941320e61e58841842082102),(4,p 0x2135ad1494911ce61a2108),(2,p 0x84d6b44a521ce7162108)] ?_
  decide +kernel

theorem step115108 : Forces 17 181 16 [1,6,4,15,0,8,0,9,0,14,12,13,0,0,3,2] [] Required := by
  refine collision 1 4 10 12 25 ?_
  decide +kernel

theorem step115109 : Forces 17 181 16 [1,6,4,0,15,8,0,9,0,14,12,13,0,0,3,2] [] Required := by
  refine priced 9998 [(204,p 0x430a0d6106ac6b5464c4a0b94730939478c41862083102),(612,p 0x430a0d60d6ac6b5464b4a0a92730839468c41862083102),(1021,p 0xf9ad6894a439ce)] ?_
  decide +kernel

theorem step115110 : Forces 17 181 16 [1,6,4,0,0,8,15,9,0,14,12,13,0,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x430a0d6106ac6b5464c4a05a4e29262678e41862083102),(257,p 0x430a0d6106ac6b5464c4a05a4e29262678c41862083102),(256,p 0x42d9ad61525281a48841842082102),(1026,p 0x10b66b584c94a06922106)] ?_
  decide +kernel

theorem step115111 : Forces 17 181 16 [1,6,4,0,0,8,0,9,15,14,12,13,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x10c2835841ab1ad51728e62278c41862083102),(666,p 0x10b66b584473986922106)] ?_
  decide +kernel

theorem step115112 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,13,15,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x2141cd20e60f72cc96941524e62268c41862083102),(357,p 0x84e734a92941120e61a48841842082102),(715,p 0x39ce12948739c294a),(1071,p 0x94a439ce)] ?_
  decide +kernel

theorem step115113 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,13,0,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step91111 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,14,12,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step115107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115108⟩, step115109⟩, True.intro⟩, step115110⟩, True.intro⟩, step115111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115112⟩, step115113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91112 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,13,14,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839841cb36c96941524e62268c41862083102),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91113 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,13,0,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x35ad2a4a521ce7162108)] ?_
  decide +kernel

theorem step71834 : Forces 17 181 14 [1,6,4,0,0,8,0,9,0,0,12,13,0,0,3,2] [] Required := by
  refine splitGap ?_ step91106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91107⟩, step91108⟩, True.intro⟩, step91109⟩, True.intro⟩, step91110⟩, step91111⟩, True.intro⟩, True.intro⟩, step91112⟩, step91113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91114 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,0,13,0,3,2] [14] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b36c98941728e62678c41862083102),(4,p 0x10a0e6a1418b36c96941728e62278c41862083102),(12,p 0x10a0e6a1398b36c96941524e62278c41852082902),(8,p 0x10a0e69b318b32b94941320e61e58841842082102),(4,p 0x839c64c62cb9494911ce61a2108),(2,p 0x839c318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step91115 : Forces 17 181 15 [1,6,4,14,0,8,0,9,0,0,12,0,13,0,3,2] [] Required := by
  refine priced 10000 [(18,p 0x8507350a0c59d6cc4a0b94731320a41051872883942),(114,p 0x8507350a0c59b6cc4a0b9473131ca40e51872883942),(18,p 0x8507350a0c59b64c4a0b9473131ca40e51872883942),(246,p 0x85073509cc59b64b4a0a94731118a40c51862883142),(13,p 0x85073509cc59b64b4a0a92731118a40c51852882942),(42,p 0x850734e9ac5995cb4a0990730f18a40a51852882942),(464,p 0x2141cd3a6b1665729282641cc3c52902946),(41,p 0x2141cd366b1665729282641cc3c52902946),(5,p 0x2139cd36631665525282239cc3452902946),(36,p 0x41ce36631665525282239cc3452902946),(5,p 0x41ce3663165d525282239cc3452902946),(39,p 0x41ce3263165d525282239cc3452902946),(4,p 0x839c64c62cbaa4a50447398314a),(41,p 0x839c64c62cbaa4a50447398294a),(91,p 0x839c64c62cb92948839c294a),(5,p 0x839c64c62ca92948839c294a),(986,p 0x1ce70c630a92948739c294a),(135,p 0xe73863185494a439ce)] ?_
  decide +kernel

theorem step91116 : Forces 17 181 15 [1,6,4,0,14,8,0,9,0,0,12,0,13,0,3,2] [] Required := by
  refine priced 5003 [(121,p 0x8507350a0c59b64c4a0b94730939478e41862083102),(28,p 0x8507350a0c59b64b4a0b94730939478e41862083102),(121,p 0x8507350a0c59b64b4a0b94730939478c41862083102),(28,p 0x8507350a0c59b64b4a0a92730839468c41862083102),(84,p 0x85073509ac5995cb4a0a92730839468c41862083102),(335,p 0xf73863185494a439ce)] ?_
  decide +kernel

theorem step91117 : Forces 17 181 15 [1,6,4,0,0,8,14,9,0,0,12,0,13,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x8507350a0c59b64b4a05a4e29262678e41862083102),(441,p 0x2141cd3663165d525281a48841842082102),(295,p 0xe73863185494a4294a),(735,p 0x318c2a4a52)] ?_
  decide +kernel

theorem step115114 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,0,12,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b314918a41728e62678c41862083102),(4,p 0x8507350a0c59b314916a41728e62278c41862083102),(12,p 0x85073509cc59b314916a41524e62278c41852082902),(8,p 0x850734d98c5992d4914a41320e61e58841842082102),(4,p 0x839c64c62cb94a4911ce61a2108),(2,p 0x20e70c63052941ce7162108)] ?_
  decide +kernel

theorem step115115 : Forces 17 181 16 [1,6,4,15,0,8,0,9,14,0,12,0,13,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x42839a85062cd98a48b520b9473111ca40c51862883142),(666,p 0x20e719318b2e5292447398314a)] ?_
  decide +kernel

theorem step115116 : Forces 17 181 16 [1,6,4,0,15,8,0,9,14,0,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step115117 : Forces 17 181 16 [1,6,4,0,0,8,15,9,14,0,12,0,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step146057 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,15,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step146058 : Forces 17 181 17 [1,6,4,16,0,8,0,9,14,15,12,0,13,0,3,2] [] Required := by
  refine collision 0 4 9 11 27 ?_
  decide +kernel

theorem step146059 : Forces 17 181 17 [1,6,4,0,16,8,0,9,14,15,12,0,13,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0e6a1358b1ac50c624a92730839468c41862083102),(385,p 0x41ce18c6111ce6122106),(1923,p 0x1ce70c63039ce)] ?_
  decide +kernel

theorem step168215 : Forces 17 181 18 [1,6,4,0,0,8,16,9,14,15,12,0,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step168216 : Forces 17 181 18 [1,6,4,17,0,8,16,9,14,15,12,0,13,0,3,2] [] Required := by
  refine collision 1 4 9 11 27 ?_
  decide +kernel

theorem step168217 : Forces 17 181 18 [1,6,4,0,17,8,16,9,14,15,12,0,13,0,3,2] [] Required := by
  refine collision 4 7 8 11 41 ?_
  decide +kernel

theorem step168218 : Forces 17 181 18 [1,6,4,0,0,8,16,9,14,15,12,17,13,0,3,2] [] Required := by
  refine collision 8 10 10 12 29 ?_
  decide +kernel

theorem step168219 : Forces 17 181 18 [1,6,4,0,0,8,16,9,14,15,12,0,13,17,3,2] [] Required := by
  refine collision 5 8 12 15 33 ?_
  decide +kernel

theorem step146060 : Forces 17 181 17 [1,6,4,0,0,8,16,9,14,15,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step168215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168216⟩, step168217⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168218⟩, True.intro⟩, step168219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146061 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,15,12,16,13,0,3,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step146062 : Forces 17 181 17 [1,6,4,0,0,8,0,9,14,15,12,0,13,16,3,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step115118 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,15,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146058⟩, step146059⟩, True.intro⟩, step146060⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146061⟩, True.intro⟩, step146062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115119 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,0,12,15,13,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x42839a41cc20e59b314918a41728e62678c41862083102),(333,p 0x850734b94a49120e61a48841842082102)] ?_
  decide +kernel

theorem step115120 : Forces 17 181 16 [1,6,4,0,0,8,0,9,14,0,12,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xc63052941ce7162108)] ?_
  decide +kernel

theorem step91118 : Forces 17 181 15 [1,6,4,0,0,8,0,9,14,0,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115115⟩, step115116⟩, True.intro⟩, step115117⟩, True.intro⟩, True.intro⟩, step115118⟩, True.intro⟩, step115119⟩, True.intro⟩, step115120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115121 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,0,13,0,3,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628c98941728e62678c41862083102),(4,p 0x8507350a0c58d628c96941728e62278c41862083102),(12,p 0x85073509cc58d628c96941524e62278c41852082902),(8,p 0x850734d98c58c628b94941320e61e58841842082102),(4,p 0x20e719318b1494911ce61a2108),(2,p 0x20e70c6304a521ce7162108)] ?_
  decide +kernel

theorem step115122 : Forces 17 181 16 [1,6,4,15,0,8,0,9,0,14,12,0,13,0,3,2] [] Required := by
  refine collision 0 4 9 11 26 ?_
  decide +kernel

theorem step115123 : Forces 17 181 16 [1,6,4,0,15,8,0,9,0,14,12,0,13,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x42839a84d62c6b145cb4a0a92730839468c41862083102),(2500,p 0x39ce18c6094a439ce)] ?_
  decide +kernel

theorem step146063 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,14,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b1464c4a05a4e29262678c41862083102),(4,p 0x42839a85062c6b1464b4a05a4e29262278c41862083102),(12,p 0x42839a84e62c6b1464b4a0524e25262278c41852082902),(8,p 0x2141cd366316318a2e525025271e58841842082102),(4,p 0x41ce32631629291a2108),(2,p 0x1073863182529162108)] ?_
  decide +kernel

theorem step146064 : Forces 17 181 17 [1,6,4,16,0,8,15,9,0,14,12,0,13,0,3,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step146065 : Forces 17 181 17 [1,6,4,0,16,8,15,9,0,14,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step168220 : Forces 17 181 18 [1,6,4,0,0,8,15,9,16,14,12,0,13,0,3,2] [17] Required := by
  refine priced 282 [(4,p 0x8507350a0c58d628631231882678c41862083102),(4,p 0x42839a85062c6b1431892278c41862083102),(12,p 0x42839a84e62c6b1431892278c41852082902),(8,p 0x2141cd366316318a1e58841842082102),(4,p 0x20e719318b1a2108),(2,p 0x839c318c162108)] ?_
  decide +kernel

theorem step168221 : Forces 17 181 18 [1,6,4,17,0,8,15,9,16,14,12,0,13,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x2141cd428316358a18c4911ca40c51862883142),(666,p 0x839c64c62c314a)] ?_
  decide +kernel

theorem step168222 : Forces 17 181 18 [1,6,4,0,17,8,15,9,16,14,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 25 ?_
  decide +kernel

theorem step168223 : Forces 17 181 18 [1,6,4,0,0,8,15,9,16,14,12,17,13,0,3,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step168224 : Forces 17 181 18 [1,6,4,0,0,8,15,9,16,14,12,0,13,17,3,2] [] Required := by
  refine collision 8 10 12 14 30 ?_
  decide +kernel

theorem step146066 : Forces 17 181 17 [1,6,4,0,0,8,15,9,16,14,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step168220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step168221⟩, step168222⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168223⟩, True.intro⟩, step168224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146067 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,14,12,16,13,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x10a0e690730739664b4a0524e25262268c41862083102),(2,p 0x109ee69525281a48841842082102),(4,p 0x94a4294a)] ?_
  decide +kernel

theorem step146068 : Forces 17 181 17 [1,6,4,0,0,8,15,9,0,14,12,0,13,16,3,2] [] Required := by
  refine collision 5 8 12 15 32 ?_
  decide +kernel

theorem step115124 : Forces 17 181 16 [1,6,4,0,0,8,15,9,0,14,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146064⟩, step146065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146066⟩, True.intro⟩, True.intro⟩, step146067⟩, True.intro⟩, step146068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146069 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,14,12,0,13,0,3,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b14318918c41728e62678c41862083102),(4,p 0x2141cd428316358a18c49728e62278c41862083102),(12,p 0x2141cd427316358a18c49524e62278c41852082902),(8,p 0x10a0e69b318b18c51320e61e58841842082102),(4,p 0x10738c98c5911ce61a2108),(2,p 0x1073863181ce7162108)] ?_
  decide +kernel

theorem step146070 : Forces 17 181 17 [1,6,4,16,0,8,0,9,15,14,12,0,13,0,3,2] [] Required := by
  refine collision 1 4 9 11 26 ?_
  decide +kernel

theorem step146071 : Forces 17 181 17 [1,6,4,0,16,8,0,9,15,14,12,0,13,0,3,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step146072 : Forces 17 181 17 [1,6,4,0,0,8,16,9,15,14,12,0,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step146073 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,14,12,16,13,0,3,2] [] Required := by
  refine collision 8 10 11 13 29 ?_
  decide +kernel

theorem step146074 : Forces 17 181 17 [1,6,4,0,0,8,0,9,15,14,12,0,13,16,3,2] [] Required := by
  refine collision 8 10 12 14 29 ?_
  decide +kernel

theorem step115125 : Forces 17 181 16 [1,6,4,0,0,8,0,9,15,14,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step146069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146070⟩, step146071⟩, True.intro⟩, step146072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146073⟩, True.intro⟩, step146074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115126 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,15,13,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x2141cd20e60f72cc96941524e62268c41862083102),(357,p 0x84e734a92941120e61a48841842082102),(715,p 0x39ce12948739c294a),(1071,p 0x94a439ce)] ?_
  decide +kernel

theorem step115127 : Forces 17 181 16 [1,6,4,0,0,8,0,9,0,14,12,0,13,15,3,2] [] Required := by
  refine priced 1 [(1,p 0xc6304a521ce7162108)] ?_
  decide +kernel

theorem step91119 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,14,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step115121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step115122⟩, step115123⟩, True.intro⟩, step115124⟩, True.intro⟩, step115125⟩, True.intro⟩, True.intro⟩, step115126⟩, True.intro⟩, step115127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91120 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,14,13,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0x850734839841cb36c96941524e62268c41862083102),(1667,p 0x5494a439ce)] ?_
  decide +kernel

theorem step91121 : Forces 17 181 15 [1,6,4,0,0,8,0,9,0,0,12,0,13,14,3,2] [] Required := by
  refine priced 1 [(1,p 0x318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step71835 : Forces 17 181 14 [1,6,4,0,0,8,0,9,0,0,12,0,13,0,3,2] [] Required := by
  refine splitGap ?_ step91114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step91115⟩, step91116⟩, True.intro⟩, step91117⟩, True.intro⟩, step91118⟩, step91119⟩, True.intro⟩, step91120⟩, True.intro⟩, step91121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71836 : Forces 17 181 14 [1,6,4,0,0,8,0,9,0,0,12,0,0,13,3,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

end Pure17L181

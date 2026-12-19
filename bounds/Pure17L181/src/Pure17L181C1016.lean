import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53072 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,10,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53073 : Forces 17 181 13 [1,3,12,0,0,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884206962108)] ?_
  decide +kernel

theorem step53074 : Forces 17 181 13 [1,3,0,12,0,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x8616cc5a862d254a41c99e39482c518828c2),(666,p 0x85d64c5a85ad254a41c89e314824418820c2),(667,p 0x192d6b1a294a),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step89114 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89115 : Forces 17 181 15 [1,3,14,0,12,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89116 : Forces 17 181 15 [1,3,0,14,12,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x430b662d431692e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step110928 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,10,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110929 : Forces 17 181 16 [1,3,15,0,12,14,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110930 : Forces 17 181 16 [1,3,0,15,12,14,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10c2d98b50c5a4b948389418420a2c518828c2),(555,p 0x8616cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110931 : Forces 17 181 16 [1,3,0,0,12,14,9,15,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step140081 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,10,15,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140082 : Forces 17 181 17 [1,3,16,0,12,14,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step140083 : Forces 17 181 17 [1,3,0,16,12,14,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863125ca41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step140084 : Forces 17 181 17 [1,3,0,0,12,14,9,16,8,10,15,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step163600 : Forces 17 181 18 [1,3,0,0,12,14,9,0,8,10,15,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163601 : Forces 17 181 18 [1,3,17,0,12,14,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177242 : Forces 17 181 20 [1,3,0,17,12,14,9,0,8,10,15,16,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177243 : Forces 17 181 20 [1,3,19,17,12,14,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 23 ?_
  decide +kernel

theorem step177244 : Forces 17 181 20 [1,3,0,17,12,14,9,19,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 3 7 7 11 52 ?_
  decide +kernel

theorem step177245 : Forces 17 181 20 [1,3,0,17,12,14,9,0,8,10,15,16,19,6,5,2] [] Required := by
  refine collision 9 11 12 14 25 ?_
  decide +kernel

theorem step174313 : Forces 17 181 19 [1,3,0,17,12,14,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163602 : Forces 17 181 18 [1,3,0,17,12,14,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174313
  decide +kernel

theorem step163603 : Forces 17 181 18 [1,3,0,0,12,14,9,17,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163604 : Forces 17 181 18 [1,3,0,0,12,14,9,0,8,10,15,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step140085 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163601⟩, step163602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140086 : Forces 17 181 17 [1,3,0,0,12,14,9,0,8,10,15,0,16,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x85062c831435892e5a0e29061282913c618830c2),(3,p 0x64c62c990838b1c318818c2),(1,p 0x64c62c89083891c318818c2)] ?_
  decide +kernel

theorem step110932 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140082⟩, step140083⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140085⟩, step140086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110933 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,10,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac3a62d431692e520e250610828f2c518828c2),(477,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110934 : Forces 17 181 16 [1,3,0,0,12,14,9,0,8,10,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89117 : Forces 17 181 15 [1,3,0,0,12,14,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110929⟩, step110930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110931⟩, True.intro⟩, True.intro⟩, step110932⟩, step110933⟩, step110934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89118 : Forces 17 181 15 [1,3,0,0,12,0,9,14,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(208,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(521,p 0x430ba62d4316916b40b59c990628f2c518828c2),(209,p 0x2185b316a18b48b5a0990628f2c518828c2),(104,p 0x85964b5a878e628b1c318818c2),(156,p 0x6d964b5a878c62891c318818c2),(260,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step110935 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,10,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110936 : Forces 17 181 16 [1,3,15,0,12,0,9,0,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110937 : Forces 17 181 16 [1,3,0,15,12,0,9,0,8,10,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c631431892e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step110938 : Forces 17 181 16 [1,3,0,0,12,15,9,0,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110939 : Forces 17 181 16 [1,3,0,0,12,0,9,15,8,10,14,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step140087 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,10,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140088 : Forces 17 181 17 [1,3,16,0,12,0,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step140089 : Forces 17 181 17 [1,3,0,16,12,0,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step163605 : Forces 17 181 18 [1,3,0,0,12,16,9,0,8,10,14,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163606 : Forces 17 181 18 [1,3,17,0,12,16,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step163607 : Forces 17 181 18 [1,3,0,17,12,16,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 29 ?_
  decide +kernel

theorem step163608 : Forces 17 181 18 [1,3,0,0,12,16,9,17,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step163609 : Forces 17 181 18 [1,3,0,0,12,16,9,0,8,10,14,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140090 : Forces 17 181 17 [1,3,0,0,12,16,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163606⟩, step163607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140091 : Forces 17 181 17 [1,3,0,0,12,0,9,16,8,10,14,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step140092 : Forces 17 181 17 [1,3,0,0,12,0,9,0,8,10,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110940 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,10,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140088⟩, step140089⟩, True.intro⟩, step140090⟩, True.intro⟩, step140091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110941 : Forces 17 181 16 [1,3,0,0,12,0,9,0,8,10,14,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89119 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,10,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110936⟩, step110937⟩, True.intro⟩, step110938⟩, True.intro⟩, step110939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110940⟩, step110941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89120 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a862d25ca41c990628f2c518828c2),(477,p 0xd6b45ad621080c63091c318818c2),(952,p 0xb5ac318c)] ?_
  decide +kernel

theorem step89121 : Forces 17 181 15 [1,3,0,0,12,0,9,0,8,10,0,0,14,6,5,2] [] Required := by
  refine priced 10000 [(68,p 0x2184e5a862d25cb41ca92628f34518828c2),(685,p 0x2174d5a862d25ca41c990628f34518828c2),(69,p 0x2174d5a862d25ca41c990628f2c518828c2),(137,p 0xcb25ad44c841c78c628b1c318818c2),(274,p 0xcae5ad44c841c78c628b1c318818c2),(137,p 0xcae5ad444841c78c62891c318818c2),(68,p 0x325ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step71518 : Forces 17 181 14 [1,3,0,0,12,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89115⟩, step89116⟩, True.intro⟩, step89117⟩, True.intro⟩, step89118⟩, True.intro⟩, True.intro⟩, step89119⟩, step89120⟩, step89121⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53075 : Forces 17 181 13 [1,3,0,0,12,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71518
  decide +kernel

theorem step89122 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,10,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41c520c4cf34618830c2),(4,p 0x86184d5a862d25cb41c520c44f34618830c2),(12,p 0x86174d5a862d25ca41c4a0c44f34518828c2),(8,p 0x85b64c5a85ad254941c420c3cb24418820c2),(4,p 0x1b6592d6a22420e3491c318818c2),(2,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89123 : Forces 17 181 15 [1,3,14,0,0,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89124 : Forces 17 181 15 [1,3,0,14,0,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step110942 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,10,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step110943 : Forces 17 181 16 [1,3,15,0,14,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110944 : Forces 17 181 16 [1,3,0,15,14,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10c2d98b50c5a4b948389418420a2c518828c2),(555,p 0x8616cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step110945 : Forces 17 181 16 [1,3,0,0,14,12,9,15,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x86184d5a862d2316816b38f34618830c2),(4,p 0x86184d5a862d22d6816b38f34618830c2),(12,p 0x430ba6ad4316916b40f34518828c2),(8,p 0x216d9316a16b48b24418820c2),(4,p 0xdb2c96b5091c318818c2),(2,p 0x36c96b5891c318818c2)] ?_
  decide +kernel

theorem step140093 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,15,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140094 : Forces 17 181 17 [1,3,16,0,14,12,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step140095 : Forces 17 181 17 [1,3,0,16,14,12,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2174c62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step140096 : Forces 17 181 17 [1,3,0,0,14,12,9,16,8,10,15,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step163610 : Forces 17 181 18 [1,3,0,0,14,12,9,0,8,10,15,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163611 : Forces 17 181 18 [1,3,17,0,14,12,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163612 : Forces 17 181 18 [1,3,0,17,14,12,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 31 ?_
  decide +kernel

theorem step163613 : Forces 17 181 18 [1,3,0,0,14,12,9,17,8,10,15,16,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163614 : Forces 17 181 18 [1,3,0,0,14,12,9,0,8,10,15,16,17,6,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step140097 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,15,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163611⟩, step163612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140098 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,15,0,16,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x85062c831435892e5a0e29061282913c618830c2),(3,p 0x64c62c990838b1c318818c2),(1,p 0x64c62c89083891c318818c2)] ?_
  decide +kernel

theorem step110946 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,10,15,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140094⟩, step140095⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140097⟩, step140098⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140099 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140100 : Forces 17 181 17 [1,3,16,0,14,12,9,0,8,10,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step140101 : Forces 17 181 17 [1,3,0,16,14,12,9,0,8,10,0,15,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step140102 : Forces 17 181 17 [1,3,0,0,14,12,9,16,8,10,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac3a62d4316916b40f2c518828c2),(477,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step140103 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step140104 : Forces 17 181 17 [1,3,0,0,14,12,9,0,8,10,0,15,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x19316a16b495250710830b24418820c2)] ?_
  decide +kernel

theorem step110947 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,10,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140100⟩, step140101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140102⟩, True.intro⟩, True.intro⟩, step140103⟩, True.intro⟩, step140104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110948 : Forces 17 181 16 [1,3,0,0,14,12,9,0,8,10,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89125 : Forces 17 181 15 [1,3,0,0,14,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110943⟩, step110944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110945⟩, True.intro⟩, True.intro⟩, step110946⟩, step110947⟩, step110948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89126 : Forces 17 181 15 [1,3,0,0,0,12,9,14,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x21861416a18b48c5a05ace4cf34618830c2),(51,p 0x21861356a18b48b5a05ace44f34618830c2),(100,p 0x2185f316a18b48b5a05ace44f34518828c2),(244,p 0x10c2e98b50c5a45ad044f34518828c2),(99,p 0x10c2e98b50c5a45ad044f2c518828c2),(300,p 0x85d64c5a85ad23cd24418820c2),(3,p 0x42cb25ad434b24318818c2),(8,p 0x3ecb25ad434b24318818c2),(180,p 0x3acb25ad434b24318818c2),(8,p 0x3acb25ad434b1c318818c2),(4,p 0x3acb25ad43491c318818c2),(140,p 0x36cb25ad43491c318818c2),(78,p 0xdb25ad62c91c318818c2),(27,p 0x64b5ac59218c6)] ?_
  decide +kernel

theorem step89127 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,10,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x430a0c590628831264c41c5a0c5533c718838c2),(667,p 0x2174c62c631454941c420c3cd24418820c2),(222,p 0x216cc62c631454941c420c3cb24418820c2),(445,p 0x6cc63042102c91c318818c2),(444,p 0x318c162108)] ?_
  decide +kernel

theorem step110949 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,10,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d264b41c520c4cf34618830c2),(4,p 0x42835884d5a862d25cb41c520c44f34618830c2),(12,p 0x42835874d5a862d25ca41c4a0c44f34518828c2),(8,p 0x426b5864c5a85ad254941c420c3cb24418820c2),(4,p 0x1ad6992d6a22420e3491c318818c2),(2,p 0x1ad68b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step110950 : Forces 17 181 16 [1,3,15,0,0,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110951 : Forces 17 181 16 [1,3,0,15,0,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2139ac3262d42d692a4a0e21061e314824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step140105 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,10,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140106 : Forces 17 181 17 [1,3,16,0,15,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step140107 : Forces 17 181 17 [1,3,0,16,15,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x8506b0d98b50c5a4b948389418420a2c518828c2),(555,p 0x4283586cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step140108 : Forces 17 181 17 [1,3,0,0,15,12,9,16,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2141ac3a62d4316916b40f2c518828c2),(477,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step163615 : Forces 17 181 18 [1,3,0,0,15,12,9,0,8,10,16,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163616 : Forces 17 181 18 [1,3,17,0,15,12,9,0,8,10,16,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step177246 : Forces 17 181 20 [1,3,0,17,15,12,9,0,8,10,16,14,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177247 : Forces 17 181 20 [1,3,19,17,15,12,9,0,8,10,16,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 40 ?_
  decide +kernel

theorem step177248 : Forces 17 181 20 [1,3,0,17,15,12,9,19,8,10,16,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step177249 : Forces 17 181 20 [1,3,0,17,15,12,9,0,8,10,16,14,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step174314 : Forces 17 181 19 [1,3,0,17,15,12,9,0,8,10,16,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step177246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163617 : Forces 17 181 18 [1,3,0,17,15,12,9,0,8,10,16,14,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step174314
  decide +kernel

theorem step163618 : Forces 17 181 18 [1,3,0,0,15,12,9,17,8,10,16,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step163619 : Forces 17 181 18 [1,3,0,0,15,12,9,0,8,10,16,14,17,6,5,2] [] Required := by
  refine collision 10 12 12 16 30 ?_
  decide +kernel

theorem step140109 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,10,16,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163616⟩, step163617⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140110 : Forces 17 181 17 [1,3,0,0,15,12,9,0,8,10,0,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step110952 : Forces 17 181 16 [1,3,0,0,15,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140106⟩, step140107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140108⟩, True.intro⟩, True.intro⟩, step140109⟩, True.intro⟩, step140110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110953 : Forces 17 181 16 [1,3,0,0,0,12,9,15,8,10,0,14,0,6,5,2] [] Required := by
  refine priced 10001 [(769,p 0x8506b0d98b50c5a45ad044d2c418820c2),(385,p 0x42835864c5a85ad244d2c418820c2),(1923,p 0xb5ac59218c6)] ?_
  decide +kernel

theorem step140111 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,10,15,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41c520c4cf34618830c2),(4,p 0x10a0d6106ac6b545cb41c520c44f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c4a0c44f34518828c2),(8,p 0x426b5854941c420c3cb24418820c2),(4,p 0x35ad22420e3491c318818c2),(2,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step140112 : Forces 17 181 17 [1,3,16,0,0,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2108162108)] ?_
  decide +kernel

theorem step140113 : Forces 17 181 17 [1,3,0,16,0,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x2139ac2a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step163620 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,10,15,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step163621 : Forces 17 181 18 [1,3,17,0,16,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step163622 : Forces 17 181 18 [1,3,0,17,16,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 33 ?_
  decide +kernel

theorem step163623 : Forces 17 181 18 [1,3,0,0,16,12,9,17,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step163624 : Forces 17 181 18 [1,3,0,0,16,12,9,0,8,10,15,14,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140114 : Forces 17 181 17 [1,3,0,0,16,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step163620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163621⟩, step163622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140115 : Forces 17 181 17 [1,3,0,0,0,12,9,16,8,10,15,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step140116 : Forces 17 181 17 [1,3,0,0,0,12,9,0,8,10,15,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step110954 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,10,15,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140112⟩, step140113⟩, step140114⟩, True.intro⟩, True.intro⟩, step140115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110955 : Forces 17 181 16 [1,3,0,0,0,12,9,0,8,10,0,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step89128 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,10,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step110949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110950⟩, step110951⟩, step110952⟩, True.intro⟩, True.intro⟩, step110953⟩, True.intro⟩, True.intro⟩, step110954⟩, True.intro⟩, step110955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89129 : Forces 17 181 15 [1,3,0,0,0,12,9,0,8,10,0,0,14,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x64b5ac42102c91c318818c2),(6667,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step71519 : Forces 17 181 14 [1,3,0,0,0,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89123⟩, step89124⟩, step89125⟩, True.intro⟩, True.intro⟩, step89126⟩, True.intro⟩, True.intro⟩, step89127⟩, step89128⟩, step89129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53076 : Forces 17 181 13 [1,3,0,0,0,12,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71519
  decide +kernel

theorem step53077 : Forces 17 181 13 [1,3,0,0,0,0,9,12,8,10,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(145,p 0x86184e5a862d2316816b3955512c518828c2),(145,p 0x430ba62d4316916b4154cf24418820c2),(1304,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step89130 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,10,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89131 : Forces 17 181 15 [1,3,14,0,0,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step89132 : Forces 17 181 15 [1,3,0,14,0,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(222,p 0x430a0c590628831264c41cbaa49483c718838c2),(222,p 0x216cc62c631454941c89e294824418820c2),(889,p 0x216cc62c631454941c79e294824418820c2),(667,p 0x318c1a294a)] ?_
  decide +kernel

theorem step110956 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,10,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step110957 : Forces 17 181 16 [1,3,15,0,14,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step110958 : Forces 17 181 16 [1,3,0,15,14,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c631431892e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step140117 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,10,12,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140118 : Forces 17 181 17 [1,3,16,0,14,15,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step140119 : Forces 17 181 17 [1,3,0,16,14,15,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step140120 : Forces 17 181 17 [1,3,0,0,14,15,9,16,8,10,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140121 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,10,12,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140122 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,10,12,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step110959 : Forces 17 181 16 [1,3,0,0,14,15,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140118⟩, step140119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140121⟩, step140122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110960 : Forces 17 181 16 [1,3,0,0,14,0,9,15,8,10,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step110961 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,10,12,15,0,6,5,2] [] Required := by
  refine priced 10005 [(286,p 0x2141ac20d5906a8835264c41cb9462913c718838c2),(857,p 0x426b5854941c78e628b24418820c2),(571,p 0x421018c61218c6),(286,p 0x63182108)] ?_
  decide +kernel

theorem step110962 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,10,12,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89133 : Forces 17 181 15 [1,3,0,0,14,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110957⟩, step110958⟩, True.intro⟩, step110959⟩, True.intro⟩, step110960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110961⟩, step110962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89134 : Forces 17 181 15 [1,3,0,0,0,14,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(247,p 0x430a0c590628831264c41c5a0c5533c718838c2),(247,p 0x216cc62c631454941c420c3cb24418820c2),(741,p 0x10b66316318a2a4a0e3cb24418820c2),(123,p 0x6cc63042102c91c318818c2),(494,p 0x318c162108)] ?_
  decide +kernel

theorem step89135 : Forces 17 181 15 [1,3,0,0,0,0,9,14,8,10,12,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step89136 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,10,12,14,0,6,5,2] [] Required := by
  refine priced 9996 [(222,p 0x42835841ab20d5106a4c9883975513c718838c2),(445,p 0x84d6b0a9283913cb24418820c2),(666,p 0x84d6b0a92838f3cb24418820c2),(667,p 0x6962108)] ?_
  decide +kernel

theorem step89137 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,10,12,0,14,6,5,2] [] Required := by
  refine priced 10003 [(230,p 0x21418b20c50e624c9683954cf2c518828c2),(575,p 0x6cc62ca92838f34b1c318818c2),(1839,p 0x64c62c890838f3491c318818c2),(230,p 0x318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71520 : Forces 17 181 14 [1,3,0,0,0,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89131⟩, step89132⟩, step89133⟩, step89134⟩, True.intro⟩, step89135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89136⟩, step89137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53078 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,10,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71520
  decide +kernel

theorem step53079 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,10,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(571,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(572,p 0x8506b0c98b50c5a4a9483913cd24418820c2),(286,p 0x6b5a2d6b10840d2c91c318818c2),(571,p 0x5ad621081a59218c6),(1143,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step53080 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,10,0,0,12,6,5,2] [] Required := by
  refine collision 8 10 12 14 18 ?_
  decide +kernel

theorem step28776 : Forces 17 181 12 [1,3,0,0,0,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53073⟩, step53074⟩, step53075⟩, step53076⟩, True.intro⟩, step53077⟩, True.intro⟩, True.intro⟩, step53078⟩, step53079⟩, step53080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11879 : Forces 17 181 11 [1,3,0,0,0,0,9,0,8,10,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28776
  decide +kernel

theorem step53081 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,0,10,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c9683954cf34618830c2),(4,p 0x10c283166cc524b96839544f34618830c2),(12,p 0x10c273166cc524b94839344f34518828c2),(8,p 0x10b6631664b524a9283913cb24418820c2),(4,p 0xdb263165ca524890838f3491c318818c2),(2,p 0x366318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53082 : Forces 17 181 13 [1,3,12,0,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084206962108)] ?_
  decide +kernel

theorem step89138 : Forces 17 181 15 [1,3,0,12,0,0,9,0,8,0,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step89139 : Forces 17 181 15 [1,3,14,12,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step89140 : Forces 17 181 15 [1,3,0,12,14,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac59931492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step110963 : Forces 17 181 16 [1,3,0,12,0,14,9,0,8,0,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step110964 : Forces 17 181 16 [1,3,15,12,0,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step110965 : Forces 17 181 16 [1,3,0,12,15,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(909,p 0x10c2731664c524b948389418420a2c518828c2),(227,p 0x42c98c5972d49264a0e24418820c2),(455,p 0x18c60a52818c6)] ?_
  decide +kernel

theorem step110966 : Forces 17 181 16 [1,3,0,12,0,14,9,15,8,0,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step110967 : Forces 17 181 16 [1,3,0,12,0,14,9,0,8,15,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step110968 : Forces 17 181 16 [1,3,0,12,0,14,9,0,8,0,10,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e25061e39482c518828c2),(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step110969 : Forces 17 181 16 [1,3,0,12,0,14,9,0,8,0,10,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89141 : Forces 17 181 15 [1,3,0,12,0,14,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110964⟩, True.intro⟩, step110965⟩, True.intro⟩, True.intro⟩, step110966⟩, True.intro⟩, step110967⟩, True.intro⟩, step110968⟩, step110969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89142 : Forces 17 181 15 [1,3,0,12,0,0,9,14,8,0,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(857,p 0x4309cc599314916a40b51c9a239482c518828c2),(286,p 0x10b663165ca52489a294824418820c2),(571,p 0xc630529434529418c6)] ?_
  decide +kernel

theorem step89143 : Forces 17 181 15 [1,3,0,12,0,0,9,0,8,14,10,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863125ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step89144 : Forces 17 181 15 [1,3,0,12,0,0,9,0,8,0,10,14,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x42835835ab3262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step89145 : Forces 17 181 15 [1,3,0,12,0,0,9,0,8,0,10,0,14,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x213d8b3262925ca41c99e39482c518828c2),(666,p 0x1b318b325a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step71521 : Forces 17 181 14 [1,3,0,12,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89139⟩, True.intro⟩, step89140⟩, step89141⟩, True.intro⟩, step89142⟩, True.intro⟩, step89143⟩, True.intro⟩, step89144⟩, step89145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53083 : Forces 17 181 13 [1,3,0,12,0,0,9,0,8,0,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71521
  decide +kernel

end Pure17L181

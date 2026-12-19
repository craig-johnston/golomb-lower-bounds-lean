import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step53108 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,9,0,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c309ab50c5a4c9683954cf34618830c2),(4,p 0x10c309ab50c5a4b96839544f34618830c2),(12,p 0x10c2e9ab50c5a4b94839344f34518828c2),(8,p 0x10b6c98b50b5a4a9283913cb24418820c2),(4,p 0x6d964b5a8890838f3491c318818c2),(2,p 0x6d92d6b10840d2c91c318818c2)] ?_
  decide +kernel

theorem step53109 : Forces 17 181 13 [1,3,12,0,0,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884206962108)] ?_
  decide +kernel

theorem step53110 : Forces 17 181 13 [1,3,0,12,0,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x8616cc5a862d254a41c99e39482c518828c2),(666,p 0x85d64c5a85ad254a41c89e314824418820c2),(667,p 0x192d6b1a294a),(1333,p 0x5ad6)] ?_
  decide +kernel

theorem step89202 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41ca92628f34618830c2),(4,p 0x86184d5a862d25cb41ca90628f34618830c2),(12,p 0x86174d5a862d25ca41c990628f34518828c2),(8,p 0x85b64c5a85ad254941c88e628b24418820c2),(4,p 0x36cb25ad444841c78c62891c318818c2),(2,p 0xdb25ad621080c63091c318818c2)] ?_
  decide +kernel

theorem step89203 : Forces 17 181 15 [1,3,14,0,12,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step89204 : Forces 17 181 15 [1,3,0,14,12,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x430b662d431692e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step111096 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,9,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111097 : Forces 17 181 16 [1,3,15,0,12,14,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5884202108)] ?_
  decide +kernel

theorem step111098 : Forces 17 181 16 [1,3,0,15,12,14,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x10c2d98b50c5a4b948389418420a2c518828c2),(555,p 0x8616cc5a862d254a41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step111099 : Forces 17 181 16 [1,3,0,0,12,14,10,15,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x430b662d4316916b40f2c518828c2),(417,p 0x216592d6a16b48b1c318818c2),(417,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step111100 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,9,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step140315 : Forces 17 181 17 [1,3,0,0,12,14,10,0,8,9,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140316 : Forces 17 181 17 [1,3,16,0,12,14,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step140317 : Forces 17 181 17 [1,3,0,16,12,14,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step140318 : Forces 17 181 17 [1,3,0,0,12,14,10,16,8,9,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step174377 : Forces 17 181 19 [1,3,0,0,12,14,10,0,8,9,16,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step174378 : Forces 17 181 19 [1,3,18,0,12,14,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step177270 : Forces 17 181 20 [1,3,0,18,12,14,10,0,8,9,16,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177271 : Forces 17 181 20 [1,3,19,18,12,14,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 40 ?_
  decide +kernel

theorem step177272 : Forces 17 181 20 [1,3,0,18,12,14,10,19,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step177273 : Forces 17 181 20 [1,3,0,18,12,14,10,0,8,9,16,15,19,6,5,2] [] Required := by
  refine collision 3 5 12 15 30 ?_
  decide +kernel

theorem step174379 : Forces 17 181 19 [1,3,0,18,12,14,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174380 : Forces 17 181 19 [1,3,0,0,12,14,10,18,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step174381 : Forces 17 181 19 [1,3,0,0,12,14,10,0,8,9,16,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 16 31 ?_
  decide +kernel

theorem step163746 : Forces 17 181 18 [1,3,0,0,12,14,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174378⟩, step174379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174380⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140319 : Forces 17 181 17 [1,3,0,0,12,14,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step163746
  decide +kernel

theorem step140320 : Forces 17 181 17 [1,3,0,0,12,14,10,0,8,9,0,15,16,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x3a6ad431692e520e250610828f34518828c2),(1,p 0x19316a16b495250710830b24418820c2)] ?_
  decide +kernel

theorem step111101 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140316⟩, step140317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140318⟩, True.intro⟩, True.intro⟩, step140319⟩, True.intro⟩, step140320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111102 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,9,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89205 : Forces 17 181 15 [1,3,0,0,12,14,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111097⟩, step111098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111099⟩, True.intro⟩, True.intro⟩, step111100⟩, step111101⟩, step111102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89206 : Forces 17 181 15 [1,3,0,0,12,0,10,14,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(208,p 0x430ba62d4316916b40b59ca92628f2c518828c2),(521,p 0x430ba62d4316916b40b59c990628f2c518828c2),(209,p 0x2185b316a18b48b5a0990628f2c518828c2),(104,p 0x85964b5a878e628b1c318818c2),(156,p 0x6d964b5a878c62891c318818c2),(260,p 0x6d92d6b0c63091c318818c2)] ?_
  decide +kernel

theorem step111103 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111104 : Forces 17 181 16 [1,3,15,0,12,0,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step111105 : Forces 17 181 16 [1,3,0,15,12,0,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 10001 [(333,p 0x2184e62c631431892e5a0e4c831439882c518828c2),(334,p 0x2184e62c631431892e520e4c731439882c518828c2),(666,p 0x85b318b18c51525071e398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step140321 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,9,14,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140322 : Forces 17 181 17 [1,3,16,0,12,15,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step140323 : Forces 17 181 17 [1,3,0,16,12,15,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4309ac58c62863125ca41c4a0c2c518828c2)] ?_
  decide +kernel

theorem step140324 : Forces 17 181 17 [1,3,0,0,12,15,10,16,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c27316318a18c48f2c518828c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step174382 : Forces 17 181 19 [1,3,0,0,12,15,10,0,8,9,14,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step174383 : Forces 17 181 19 [1,3,18,0,12,15,10,0,8,9,14,16,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step174384 : Forces 17 181 19 [1,3,0,18,12,15,10,0,8,9,14,16,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 30 ?_
  decide +kernel

theorem step174385 : Forces 17 181 19 [1,3,0,0,12,15,10,18,8,9,14,16,0,6,5,2] [] Required := by
  refine priced 10002 [(345,p 0x8506b0835641aa20d4933c718838c2),(1034,p 0x1ed68b1c318818c2),(1724,p 0x1218c6)] ?_
  decide +kernel

theorem step174386 : Forces 17 181 19 [1,3,0,0,12,15,10,0,8,9,14,16,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163747 : Forces 17 181 18 [1,3,0,0,12,15,10,0,8,9,14,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step174382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174383⟩, step174384⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174386⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140325 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,9,14,16,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step163747
  decide +kernel

theorem step140326 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,9,14,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111106 : Forces 17 181 16 [1,3,0,0,12,15,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140322⟩, step140323⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140325⟩, step140326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111107 : Forces 17 181 16 [1,3,0,0,12,0,10,15,8,9,14,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step140327 : Forces 17 181 17 [1,3,0,0,12,0,10,0,8,9,14,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140328 : Forces 17 181 17 [1,3,16,0,12,0,10,0,8,9,14,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step140329 : Forces 17 181 17 [1,3,0,16,12,0,10,0,8,9,14,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step140330 : Forces 17 181 17 [1,3,0,0,12,16,10,0,8,9,14,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140331 : Forces 17 181 17 [1,3,0,0,12,0,10,16,8,9,14,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6ac990628d2c518828c2),(1,p 0x18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step140332 : Forces 17 181 17 [1,3,0,0,12,0,10,0,8,9,14,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 16 29 ?_
  decide +kernel

theorem step111108 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,9,14,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140328⟩, step140329⟩, True.intro⟩, step140330⟩, True.intro⟩, step140331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111109 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,9,14,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89207 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111104⟩, step111105⟩, True.intro⟩, step111106⟩, True.intro⟩, step111107⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111108⟩, step111109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89208 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x42835874c5a862d25ca41c990628f2c518828c2),(477,p 0xd6b45ad621080c63091c318818c2),(952,p 0xb5ac318c)] ?_
  decide +kernel

theorem step89209 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,9,0,0,14,6,5,2] [] Required := by
  refine priced 10002 [(175,p 0x2184e5a862d25cb41ca92628f2c518828c2),(527,p 0x216cc5a862d25ca41c88e628f2c518828c2),(175,p 0x1b64b5a85ad254941c78e628b1c318818c2),(1053,p 0x32b96b50942078c628b1c318818c2),(526,p 0x192d6b1084063182108)] ?_
  decide +kernel

theorem step71529 : Forces 17 181 14 [1,3,0,0,12,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89203⟩, step89204⟩, True.intro⟩, step89205⟩, True.intro⟩, step89206⟩, True.intro⟩, True.intro⟩, step89207⟩, step89208⟩, step89209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53111 : Forces 17 181 13 [1,3,0,0,12,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71529
  decide +kernel

theorem step89210 : Forces 17 181 15 [1,3,0,0,0,12,10,0,8,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a862d264b41c520c4cf34618830c2),(4,p 0x86184d5a862d25cb41c520c44f34618830c2),(12,p 0x86174d5a862d25ca41c4a0c44f34518828c2),(8,p 0x85b64c5a85ad254941c420c3cb24418820c2),(4,p 0x1b6592d6a22420e3491c318818c2),(2,p 0x1b64b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step89211 : Forces 17 181 15 [1,3,14,0,0,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step89212 : Forces 17 181 15 [1,3,0,14,0,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x42eb262d42d692a4a0e21061e314824418820c2),(1666,p 0x64b5ac294a)] ?_
  decide +kernel

theorem step111110 : Forces 17 181 16 [1,3,0,0,14,12,10,0,8,9,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad43169325a0e290612828f34618830c2),(4,p 0x430c26ad431692e5a0e290610828f34618830c2),(12,p 0x430ba6ad431692e520e250610828f34518828c2),(8,p 0x216d9316a16b495250710830b24418820c2),(4,p 0x6d964b5a889083891c318818c2),(2,p 0x6d92d6b1084091c318818c2)] ?_
  decide +kernel

theorem step111111 : Forces 17 181 16 [1,3,15,0,14,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(10000,p 0xc96b5884202108)] ?_
  decide +kernel

theorem step111112 : Forces 17 181 16 [1,3,0,15,14,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x85d64c5a85ad254941c420c24418820c2),(1666,p 0x325ad6)] ?_
  decide +kernel

theorem step111113 : Forces 17 181 16 [1,3,0,0,14,12,10,15,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x430b662d4316916b40f2c518828c2),(417,p 0x216592d6a16b48b1c318818c2),(417,p 0xeb2b96b50b1c318818c2)] ?_
  decide +kernel

theorem step111114 : Forces 17 181 16 [1,3,0,0,14,12,10,0,8,9,15,0,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x2185062c8314418932620e2d061482933c718838c2),(667,p 0x85d318b18c515250710830d24418820c2),(222,p 0x85b318b18c515250710830b24418820c2),(445,p 0x1b318c1084091c318818c2),(444,p 0xc6302108)] ?_
  decide +kernel

theorem step140333 : Forces 17 181 17 [1,3,0,0,14,12,10,0,8,9,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step140334 : Forces 17 181 17 [1,3,16,0,14,12,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step140335 : Forces 17 181 17 [1,3,0,16,14,12,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x4283586cc5a862d25ca41c4a0c2c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step140336 : Forces 17 181 17 [1,3,0,0,14,12,10,16,8,9,0,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step174387 : Forces 17 181 19 [1,3,0,0,14,12,10,0,8,9,16,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290612828f34618830c2),(4,p 0x8506b0835635aa2e5a0e290610828f34618830c2),(12,p 0x8506b0735635aa2e520e250610828f34518828c2),(8,p 0x109ad615250710830b24418820c2),(4,p 0xd6b489083891c318818c2),(2,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step174388 : Forces 17 181 19 [1,3,18,0,14,12,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step177274 : Forces 17 181 20 [1,3,0,18,14,12,10,0,8,9,16,15,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step177275 : Forces 17 181 20 [1,3,19,18,14,12,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 40 ?_
  decide +kernel

theorem step177276 : Forces 17 181 20 [1,3,0,18,14,12,10,19,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 36 ?_
  decide +kernel

theorem step177277 : Forces 17 181 20 [1,3,0,18,14,12,10,0,8,9,16,15,19,6,5,2] [] Required := by
  refine collision 3 5 12 16 32 ?_
  decide +kernel

theorem step174389 : Forces 17 181 19 [1,3,0,18,14,12,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step177274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174390 : Forces 17 181 19 [1,3,0,0,14,12,10,18,8,9,16,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step174391 : Forces 17 181 19 [1,3,0,0,14,12,10,0,8,9,16,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 16 31 ?_
  decide +kernel

theorem step163748 : Forces 17 181 18 [1,3,0,0,14,12,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174388⟩, step174389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140337 : Forces 17 181 17 [1,3,0,0,14,12,10,0,8,9,16,15,0,6,5,2] [] Required := by
  refine advance 8 10 ?_ step163748
  decide +kernel

theorem step140338 : Forces 17 181 17 [1,3,0,0,14,12,10,0,8,9,0,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step111115 : Forces 17 181 16 [1,3,0,0,14,12,10,0,8,9,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140334⟩, step140335⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140336⟩, True.intro⟩, True.intro⟩, step140337⟩, True.intro⟩, step140338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111116 : Forces 17 181 16 [1,3,0,0,14,12,10,0,8,9,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89213 : Forces 17 181 15 [1,3,0,0,14,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111111⟩, step111112⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111113⟩, True.intro⟩, True.intro⟩, step111114⟩, step111115⟩, step111116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89214 : Forces 17 181 15 [1,3,0,0,0,12,10,14,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step89215 : Forces 17 181 15 [1,3,0,0,0,12,10,0,8,9,14,0,0,6,5,2] [] Required := by
  refine priced 9999 [(222,p 0x430a0c590628831264c41c5a0c5533c718838c2),(667,p 0x2174c62c631454941c420c3cd24418820c2),(222,p 0x216cc62c631454941c420c3cb24418820c2),(445,p 0x6cc63042102c91c318818c2),(444,p 0x318c162108)] ?_
  decide +kernel

theorem step89216 : Forces 17 181 15 [1,3,0,0,0,12,10,0,8,9,0,14,0,6,5,2] [] Required := by
  refine priced 9997 [(192,p 0x4283588505a882d264c41c5a0c5533c718838c2),(962,p 0x42735864c5a85ad254941c420c3cd24418820c2),(384,p 0x1ad68b5ac42102c91c318818c2),(193,p 0x16b58842059218c6),(192,p 0x2d6b162108)] ?_
  decide +kernel

theorem step89217 : Forces 17 181 15 [1,3,0,0,0,12,10,0,8,9,0,0,14,6,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x64b5ac42102c91c318818c2),(6667,p 0x325ad62108162108)] ?_
  decide +kernel

theorem step71530 : Forces 17 181 14 [1,3,0,0,0,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89211⟩, step89212⟩, step89213⟩, True.intro⟩, True.intro⟩, step89214⟩, True.intro⟩, True.intro⟩, step89215⟩, step89216⟩, step89217⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53112 : Forces 17 181 13 [1,3,0,0,0,12,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71530
  decide +kernel

theorem step53113 : Forces 17 181 13 [1,3,0,0,0,0,10,12,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(145,p 0x86184e5a862d2316816b3955512c518828c2),(145,p 0x430ba62d4316916b4154cf24418820c2),(1304,p 0x216d9316a16b4913cb24418820c2)] ?_
  decide +kernel

theorem step53114 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(85,p 0x861418b20c510624c9883975533c718838c2),(86,p 0x861418b20c50f624c9883975533c718838c2),(85,p 0x861418b20c50f624c9883975513c718838c2),(941,p 0x42d98c58c628a92838f3cb24418820c2),(171,p 0x1d64c62c990838f34b1c318818c2),(427,p 0xc6306962108),(256,p 0x294a)] ?_
  decide +kernel

theorem step53115 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,9,0,12,0,6,5,2] [] Required := by
  refine priced 10001 [(571,p 0x8506b0d98b50c5a4b9483933cf2c518828c2),(572,p 0x8506b0c98b50c5a4a9483913cd24418820c2),(286,p 0x6b5a2d6b10840d2c91c318818c2),(571,p 0x5ad621081a59218c6),(1143,p 0x2d6b1a294a)] ?_
  decide +kernel

theorem step53116 : Forces 17 181 13 [1,3,0,0,0,0,10,0,8,9,0,0,12,6,5,2] [] Required := by
  refine priced 9997 [(222,p 0x42f9ab50c5a4b9483933cf2c518828c2),(222,p 0x42d98b50b5a4a9283913cd24418820c2),(667,p 0x3ac96b50b5a4990838f34b24318818c2),(1333,p 0x1b5cb5a8990838f34b1c318818c2),(223,p 0xc96b5884206962108),(444,p 0x16b5884206962108),(222,p 0xb5ac6962108)] ?_
  decide +kernel

theorem step28780 : Forces 17 181 12 [1,3,0,0,0,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step53108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53109⟩, step53110⟩, step53111⟩, step53112⟩, True.intro⟩, step53113⟩, True.intro⟩, True.intro⟩, step53114⟩, step53115⟩, step53116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11888 : Forces 17 181 11 [1,3,0,0,0,0,10,0,8,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28780
  decide +kernel

theorem step11889 : Forces 17 181 11 [1,3,0,0,0,0,0,10,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 10001 [(370,p 0x10c309ab50c5a462d05d54cf34618830c2),(410,p 0x10c2d98b50c5a45ad055544d2c518828c2),(35,p 0x10c2d98b50c5a45ad04d134d2c418820c2),(65,p 0x10b6c98b50b5a45ad04cf34d2c418820c2),(9,p 0x10b6c98b50b5a45ad04cf34d24418820c2),(26,p 0x10b6c96b50b5a45ad04cf34d24418820c2),(74,p 0x10b6c96b50b5a45ad04cf34b24418820c2),(48,p 0x85964b5a85ad244d34b1c318818c2),(124,p 0xdb25ad63cd2c91c318818c2)] ?_
  decide +kernel

theorem step11890 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,9,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2279a59218c6)] ?_
  decide +kernel

theorem step11891 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,9,0,10,0,6,5,2] [] Required := by
  refine priced 99 [(2,p 0x10a0d621396a1ab4995d544f34618830c2),(6,p 0x10a0d61b316a18b4975533cd2c518828c2),(2,p 0x109ed619316a18b4954d13cd24418820c2),(1,p 0x35ad16b5913cd2c91c318818c2),(6,p 0x2d6b2279a59218c6),(8,p 0x79a294a),(4,p 0x318c)] ?_
  decide +kernel

theorem step11892 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,9,0,0,10,6,5,2] [] Required := by
  refine priced 10000 [(2,p 0x861416a18b49965755344718838c2),(46,p 0x861416a18b4996554d13c618830c2),(2,p 0x8613d6a18b4995d54d13c618830c2),(78,p 0x861356a18b4975d544f34618830c2),(321,p 0x861316a18b49755344f34518828c2),(379,p 0x7d9316a16b4954d13cd2c418820c2),(81,p 0x6d9316a16b4954d13cb24418820c2),(308,p 0x6592d6a16b49544f3cb1c318818c2),(14,p 0xc96b59144f3491c318818c2),(43,p 0xc96b5913cd2c91c318818c2),(740,p 0x192d6b2279a59218c6),(224,p 0x325ad644f18c61218c6)] ?_
  decide +kernel

theorem step11893 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,0,9,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4995d54cf34618830c2),(4,p 0x2185062cd98a4975d544f34618830c2),(12,p 0x2184e62cd98a49755344f34518828c2),(8,p 0x216cc62cc96a4954d13cb24418820c2),(4,p 0x1b64c62cb94a49144f3491c318818c2),(2,p 0x1b318c14a5113cd2c91c318818c2)] ?_
  decide +kernel

theorem step11894 : Forces 17 181 11 [1,3,10,0,0,0,0,0,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

end Pure17L181

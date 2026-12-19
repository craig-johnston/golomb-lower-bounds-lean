import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25502 : Forces 17 181 12 [1,3,0,9,0,0,10,0,0,6,0,0,0,8,5,2] [11] Required := by
  refine priced 282 [(4,p 0x10c309ab51964b41caa6394834618830c2),(4,p 0x10c309ab5195cb41caa2394834618830c2),(12,p 0x10c2e9ab5195ca41c9a2394834518828c2),(8,p 0x10b6c98b51754941c89e294824418820c2),(4,p 0x36cb25ad455121071e314a1c318818c2),(2,p 0x36c96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25503 : Forces 17 181 12 [1,3,11,9,0,0,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 13 16 15 ?_
  decide +kernel

theorem step25504 : Forces 17 181 12 [1,3,0,9,11,0,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 10000 [(77,p 0x8618505a8eb2620e5ca31449883c718838c2),(538,p 0x86174d5a8cae520e4c8314398834518828c2),(231,p 0x85f6cc5a8cae520e44831439882c518828c2),(77,p 0x85d64c5a8baa520e44831439882c518828c2),(77,p 0x85b64c5a8baa4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step47058 : Forces 17 181 13 [1,3,0,9,0,11,10,0,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8cb25a0e290626394834618830c2),(4,p 0x86184d5a8cae5a0e290622394834618830c2),(12,p 0x86174d5a8cae520e250622394834518828c2),(8,p 0x85b64c5a8baa4a0e21061e294824418820c2),(4,p 0xdb2c96b51544841c314a1c318818c2),(2,p 0xdb25ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step47059 : Forces 17 181 13 [1,3,12,9,0,11,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47060 : Forces 17 181 13 [1,3,0,9,12,11,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step47061 : Forces 17 181 13 [1,3,0,9,0,11,10,12,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9996 [(56,p 0x430c282d46cc4a0624e2d262a49483c718838c2),(226,p 0x430c282d464c4a05a4e29262641483c718838c2),(622,p 0x21759316a2e525025271e314824418820c2),(339,p 0x216d9316a2e525025271e314824418820c2),(226,p 0x325ad6),(395,p 0x6318)] ?_
  decide +kernel

theorem step47062 : Forces 17 181 13 [1,3,0,9,0,11,10,0,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 10006 [(167,p 0x430c282d43969325a0e29062641483c718838c2),(500,p 0x430b662d431692e520e25061e39482c518828c2),(500,p 0x42db262d42d692a4a0e21061e314824418820c2),(333,p 0x325ad6)] ?_
  decide +kernel

theorem step47063 : Forces 17 181 13 [1,3,0,9,0,11,10,0,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628baa420e21061e314824418820c2),(167,p 0x42d98c58c628baa420e21061e294824418820c2)] ?_
  decide +kernel

theorem step83088 : Forces 17 181 15 [1,3,0,9,0,11,10,0,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83089 : Forces 17 181 15 [1,3,14,9,0,11,10,0,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step83090 : Forces 17 181 15 [1,3,0,9,14,11,10,0,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d46592d0714830941442083c718838c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step83091 : Forces 17 181 15 [1,3,0,9,0,11,10,14,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10002 [(72,p 0x2141ac4282d46cc4a0624e2d262a41483c718838c2),(218,p 0x2141ac427ad464c4a05a4e29262641483c718838c2),(797,p 0x109cd619316a2e525025271e314824418820c2),(145,p 0x109ad619316a2e525025271e314824418820c2),(362,p 0x5ad6)] ?_
  decide +kernel

theorem step131103 : Forces 17 181 17 [1,3,0,9,0,11,10,0,14,6,0,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290626394834618830c2),(4,p 0x2141ac426ad431692e5a0e290622394834618830c2),(12,p 0x2141ac3a6ad431692e520e250622394834518828c2),(8,p 0x2135ac3262d42d692a4a0e21061e294824418820c2),(4,p 0x35ad325ad444841c314a1c318818c2),(2,p 0x35ad16b588420294a1c318818c2)] ?_
  decide +kernel

theorem step131104 : Forces 17 181 17 [1,3,16,9,0,11,10,0,14,6,0,12,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step131105 : Forces 17 181 17 [1,3,0,9,16,11,10,0,14,6,0,12,0,8,5,2] [] Required := by
  refine priced 9994 [(120,p 0x10a0d621416a1ab499310716830a4144a083c718838c2),(482,p 0x8506b0e9ab50c5a4b94838a418420a34618830c2),(241,p 0x8506b0e9ab50c5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step131106 : Forces 17 181 17 [1,3,0,9,0,11,10,16,14,6,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0x10a0d621416a1ab48c5a062ce2d662a49483c718838c2),(117,p 0x4283586cc5a862d22d6822394834618830c2),(995,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step157092 : Forces 17 181 18 [1,3,0,9,0,11,10,0,14,6,16,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step157093 : Forces 17 181 18 [1,3,17,9,0,11,10,0,14,6,16,12,0,8,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step157094 : Forces 17 181 18 [1,3,0,9,17,11,10,0,14,6,16,12,0,8,5,2] [] Required := by
  refine collision 4 6 10 12 28 ?_
  decide +kernel

theorem step157095 : Forces 17 181 18 [1,3,0,9,0,11,10,17,14,6,16,12,0,8,5,2] [] Required := by
  refine priced 9996 [(222,p 0x10a0d6106ac835435a92a49483c718838c2),(889,p 0x2139ac1e314824418820c2),(222,p 0x1f35ac1e314824418820c2)] ?_
  decide +kernel

theorem step157096 : Forces 17 181 18 [1,3,0,9,0,11,10,0,14,6,16,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step131107 : Forces 17 181 17 [1,3,0,9,0,11,10,0,14,6,16,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step157092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157093⟩, True.intro⟩, step157094⟩, True.intro⟩, True.intro⟩, step157095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131108 : Forces 17 181 17 [1,3,0,9,0,11,10,0,14,6,0,12,16,8,5,2] [] Required := by
  refine priced 10002 [(235,p 0x4272d43169325a0e29062241483c618830c2),(176,p 0x426ad431692e5a0e290622394834618830c2),(58,p 0x3a6ad431692e520e250622394834518828c2),(30,p 0x3a62d431692e520e25061e394834518828c2),(146,p 0x3a62d431692e520e25061e39482c518828c2),(29,p 0x3262d431692e520e25061e39482c518828c2),(30,p 0x3262d431692a520e25061e39482c418820c2),(58,p 0x3262d42d692a4a0e21061e39482c418820c2),(88,p 0x3262d42d692a4a0e21061e314824418820c2),(59,p 0x3262d42d692a4a0e21061e294824418820c2),(88,p 0x3262d42d692a4a0e21061a294824418820c2),(59,p 0xc96b513210716294824418820c2)] ?_
  decide +kernel

theorem step104258 : Forces 17 181 16 [1,3,0,9,0,11,10,0,14,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step131103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131104⟩, True.intro⟩, step131105⟩, True.intro⟩, True.intro⟩, step131106⟩, True.intro⟩, True.intro⟩, step131107⟩, True.intro⟩, step131108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83092 : Forces 17 181 15 [1,3,0,9,0,11,10,0,14,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104258
  decide +kernel

theorem step83093 : Forces 17 181 15 [1,3,0,9,0,11,10,0,0,6,14,12,0,8,5,2] [] Required := by
  refine priced 10006 [(341,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(114,p 0x2141ac20d58f6a8cb25a0e29062241483c618830c2),(454,p 0x84d6b0baa420e21061a314824418820c2),(114,p 0x735a5d321071a294824418820c2)] ?_
  decide +kernel

theorem step83094 : Forces 17 181 15 [1,3,0,9,0,11,10,0,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8cb25a0e290626394834618830c2),(4,p 0x84d5a8cae5a0e290622394834618830c2),(12,p 0x74d5a8cae520e250622394834518828c2),(8,p 0x64c5a8baa4a0e21061e294824418820c2),(4,p 0xc96b51544841c314a1c318818c2),(2,p 0x5ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step67775 : Forces 17 181 14 [1,3,0,9,0,11,10,0,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step83088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83089⟩, True.intro⟩, step83090⟩, True.intro⟩, True.intro⟩, step83091⟩, step83092⟩, True.intro⟩, step83093⟩, True.intro⟩, step83094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47064 : Forces 17 181 13 [1,3,0,9,0,11,10,0,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67775
  decide +kernel

theorem step47065 : Forces 17 181 13 [1,3,0,9,0,11,10,0,0,6,0,0,12,8,5,2] [] Required := by
  refine priced 10006 [(208,p 0x218505a8dae5a0e29062641483c718838c2),(105,p 0x218505a8dae5a0e290626414834618830c2),(937,p 0x1d64c5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step25505 : Forces 17 181 12 [1,3,0,9,0,11,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47059⟩, True.intro⟩, step47060⟩, True.intro⟩, True.intro⟩, step47061⟩, step47062⟩, True.intro⟩, step47063⟩, step47064⟩, step47065⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47066 : Forces 17 181 13 [1,3,0,9,0,0,10,11,0,6,0,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98940b49caa6394834618830c2),(4,p 0x86184d5a8c96940b49caa2394834618830c2),(12,p 0x86174d5a8c96940a49c9a2394834518828c2),(8,p 0x85b64c5a8b94940949c89e294824418820c2),(4,p 0x36cb25ad429291e314a1c318818c2),(2,p 0xdb25ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step47067 : Forces 17 181 13 [1,3,12,9,0,0,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47068 : Forces 17 181 13 [1,3,0,9,12,0,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step47069 : Forces 17 181 13 [1,3,0,9,0,12,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine priced 9996 [(56,p 0x430c282d46cc4a0624e2d262a49483c718838c2),(226,p 0x430c282d464c4a05a4e29262641483c718838c2),(622,p 0x21759316a2e525025271e314824418820c2),(339,p 0x216d9316a2e525025271e314824418820c2),(226,p 0x325ad6),(395,p 0x6318)] ?_
  decide +kernel

theorem step47070 : Forces 17 181 13 [1,3,0,9,0,0,10,11,12,6,0,0,0,8,5,2] [] Required := by
  refine priced 9999 [(164,p 0x430ba6ad4316918b40b59caa2414834518828c2),(164,p 0x430ba6ad4316918b40b59caa239482c518828c2),(164,p 0x2185d356a18b48b5a0aa239482c518828c2),(164,p 0x21859316a18b48b5a09a239482c518828c2),(655,p 0x10b6c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step83095 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,12,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83096 : Forces 17 181 15 [1,3,14,9,0,0,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step83097 : Forces 17 181 15 [1,3,0,9,14,0,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 28 [(1,p 0x2185062c731464c4a05a4e548314418834618830c2),(1,p 0x2184d62c631464b4a0524e44831439882c518828c2),(1,p 0x216cc62c63145ca4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step83098 : Forces 17 181 15 [1,3,0,9,0,14,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine priced 9997 [(120,p 0x2185062c831464c4a0624e2d262641483c718838c2),(241,p 0x2185062c831464c4a05a4e29262241483c618830c2),(723,p 0x10b66316318a2e525025271e314824418820c2),(121,p 0x85b318b18c51729281e314824418820c2),(361,p 0x6318)] ?_
  decide +kernel

theorem step83099 : Forces 17 181 15 [1,3,0,9,0,0,10,11,14,6,12,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c28316358a18c48c620aa6394834618830c2),(1,p 0x861398b1ac50c6249a2394834518828c2),(2,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step83100 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,12,14,0,8,5,2] [] Required := by
  refine priced 9999 [(569,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(81,p 0x10a0d60d6acc96940a49c8a239482c518828c2),(163,p 0x84d6b0b94940949c89a294824418820c2),(81,p 0x735a5ca4a079a294824418820c2),(163,p 0x735a5494a079a294824418820c2)] ?_
  decide +kernel

theorem step83101 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,12,0,14,8,5,2] [] Required := by
  refine priced 10002 [(175,p 0x10a0c590628c96940b49caa239482c518828c2),(527,p 0x109ac58d628b96940a49c8a239482c518828c2),(614,p 0xd98c58c628b94940949c89e294824418820c2),(526,p 0x1a294a)] ?_
  decide +kernel

theorem step67776 : Forces 17 181 14 [1,3,0,9,0,0,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83096⟩, True.intro⟩, step83097⟩, step83098⟩, True.intro⟩, True.intro⟩, step83099⟩, True.intro⟩, True.intro⟩, step83100⟩, step83101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47071 : Forces 17 181 13 [1,3,0,9,0,0,10,11,0,6,12,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67776
  decide +kernel

theorem step83102 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,0,12,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83103 : Forces 17 181 15 [1,3,14,9,0,0,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2141ac366ad464b4a0524e4d118a40a51852882942),(500,p 0x2141ac3662d45ca4a0524e45118a40a51852882942),(167,p 0x1d35ac3262d45494a079a2948),(1000,p 0x35ad2e5ad429291e294a),(667,p 0x35ad2e5ad425291e294a)] ?_
  decide +kernel

theorem step83104 : Forces 17 181 15 [1,3,0,9,14,0,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(351,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(176,p 0x2139ac3262d45ca4a0524e44731439882c518828c2),(351,p 0xb5ac318c)] ?_
  decide +kernel

theorem step131109 : Forces 17 181 17 [1,3,0,9,0,14,10,11,0,6,0,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131110 : Forces 17 181 17 [1,3,16,9,0,14,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step131111 : Forces 17 181 17 [1,3,0,9,16,14,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131112 : Forces 17 181 17 [1,3,0,9,0,14,10,11,16,6,0,12,0,8,5,2] [] Required := by
  refine priced 9999 [(175,p 0x10a0d621416a1ab48c5a062ce2d662a49483c718838c2),(117,p 0x4283586cc5a862d22d6822394834618830c2),(995,p 0x2139ac3262d42d691e314824418820c2)] ?_
  decide +kernel

theorem step157097 : Forces 17 181 18 [1,3,0,9,0,14,10,11,0,6,16,12,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157098 : Forces 17 181 18 [1,3,17,9,0,14,10,11,0,6,16,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step157099 : Forces 17 181 18 [1,3,0,9,17,14,10,11,0,6,16,12,0,8,5,2] [] Required := by
  refine priced 23 [(1,p 0x2141ac20d58e6a8c98940b49c524c3c618830c2),(1,p 0x10a0d60d6acc96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step157100 : Forces 17 181 18 [1,3,0,9,0,14,10,11,17,6,16,12,0,8,5,2] [] Required := by
  refine collision 7 9 10 12 28 ?_
  decide +kernel

theorem step157101 : Forces 17 181 18 [1,3,0,9,0,14,10,11,0,6,16,12,17,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x64c4a05a4e292626394834618830c2),(4,p 0x64b4a05a4e292622394834618830c2),(12,p 0x64b4a0524e252622394834518828c2),(8,p 0x2e525025271e294824418820c2),(4,p 0xa4a4314a1c318818c2),(2,p 0x94a4294a1c318818c2)] ?_
  decide +kernel

theorem step131113 : Forces 17 181 17 [1,3,0,9,0,14,10,11,0,6,16,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step157097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157098⟩, True.intro⟩, step157099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157101⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131114 : Forces 17 181 17 [1,3,0,9,0,14,10,11,0,6,0,12,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104259 : Forces 17 181 16 [1,3,0,9,0,14,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step131109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131110⟩, True.intro⟩, step131111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131112⟩, True.intro⟩, step131113⟩, True.intro⟩, step131114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83105 : Forces 17 181 15 [1,3,0,9,0,14,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104259
  decide +kernel

theorem step83106 : Forces 17 181 15 [1,3,0,9,0,0,10,11,14,6,0,12,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61d356a18b48b5a0aa2394834518828c2),(1,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(1,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step131115 : Forces 17 181 17 [1,3,0,9,0,0,10,11,0,6,14,12,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step131116 : Forces 17 181 17 [1,3,16,9,0,0,10,11,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step131117 : Forces 17 181 17 [1,3,0,9,16,0,10,11,0,6,14,12,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x8506b06b5664b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step131118 : Forces 17 181 17 [1,3,0,9,0,16,10,11,0,6,14,12,0,8,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step131119 : Forces 17 181 17 [1,3,0,9,0,0,10,11,16,6,14,12,0,8,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac1cd58d6a89a2394834518828c2),(1,p 0x84d6b089e294824418820c2)] ?_
  decide +kernel

theorem step131120 : Forces 17 181 17 [1,3,0,9,0,0,10,11,0,6,14,12,16,8,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49caa6394834618830c2),(4,p 0xc96940b49caa2394834618830c2),(12,p 0xc96940a49c9a2394834518828c2),(8,p 0xb94940949c89e294824418820c2),(4,p 0x29291e314a1c318818c2),(2,p 0x25291a294a1c318818c2)] ?_
  decide +kernel

theorem step104260 : Forces 17 181 16 [1,3,0,9,0,0,10,11,0,6,14,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step131115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131116⟩, True.intro⟩, step131117⟩, step131118⟩, True.intro⟩, True.intro⟩, step131119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83107 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,14,12,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104260
  decide +kernel

theorem step83108 : Forces 17 181 15 [1,3,0,9,0,0,10,11,0,6,0,12,14,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a8c98940b49caa6394834618830c2),(4,p 0x84d5a8c96940b49caa2394834618830c2),(12,p 0x74d5a8c96940a49c9a2394834518828c2),(8,p 0x64c5a8b94940949c89e294824418820c2),(4,p 0x325ad429291e314a1c318818c2),(2,p 0x5ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step67777 : Forces 17 181 14 [1,3,0,9,0,0,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step83102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83103⟩, True.intro⟩, step83104⟩, step83105⟩, True.intro⟩, True.intro⟩, step83106⟩, True.intro⟩, step83107⟩, True.intro⟩, step83108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47072 : Forces 17 181 13 [1,3,0,9,0,0,10,11,0,6,0,12,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67777
  decide +kernel

theorem step47073 : Forces 17 181 13 [1,3,0,9,0,0,10,11,0,6,0,0,12,8,5,2] [] Required := by
  refine priced 10000 [(769,p 0x2174d5a8c96940a49c9a2394834518828c2),(385,p 0x1b64c5a8b94940949c89e294824418820c2),(384,p 0xb5ac318c)] ?_
  decide +kernel

theorem step25506 : Forces 17 181 12 [1,3,0,9,0,0,10,11,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47067⟩, True.intro⟩, step47068⟩, step47069⟩, True.intro⟩, True.intro⟩, step47070⟩, True.intro⟩, step47071⟩, step47072⟩, step47073⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25507 : Forces 17 181 12 [1,3,0,9,0,0,10,0,11,6,0,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x8616cc5a862d25ca41c99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47074 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,11,0,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41caa6394834618830c2),(4,p 0x861418b1ac5195cb41caa2394834618830c2),(12,p 0x861398b1ac5195ca41c9a2394834518828c2),(8,p 0x85b318b18c51754941c89e294824418820c2),(4,p 0xdb2631655121071e314a1c318818c2),(2,p 0xd98c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step47075 : Forces 17 181 13 [1,3,12,9,0,0,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47076 : Forces 17 181 13 [1,3,0,9,12,0,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9998 [(38,p 0x430a0c590628eb2620e5ca31441883c718838c2),(75,p 0x430a0c590628db2620e5ca31441883c718838c2),(38,p 0x430a0c590628db25a0e5c931441883c718838c2),(178,p 0x430a0c590628db25a0e54931441883c618830c2),(160,p 0x4309cc58d628cae5a0e44831439882c518828c2),(38,p 0x42e9ac58c628bae520e44831439882c518828c2),(160,p 0x42e9ac58c628bae520e44731439882c518828c2),(244,p 0x42d98c58c628baa4a0e44731431882c518828c2)] ?_
  decide +kernel

theorem step47077 : Forces 17 181 13 [1,3,0,9,0,12,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x430a0c590628db2620e2d062641483c718838c2),(167,p 0x42d98c58c628baa4a0e21061e314824418820c2),(500,p 0x42d98c58c628baa420e21061e314824418820c2),(167,p 0x42d98c58c628baa420e21061e294824418820c2)] ?_
  decide +kernel

theorem step83109 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,11,0,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step83110 : Forces 17 181 15 [1,3,14,9,0,0,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step83111 : Forces 17 181 15 [1,3,0,9,14,0,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 28 [(1,p 0x2185062c731464c4a05a4e548314418834618830c2),(1,p 0x2184d62c631464b4a0524e44831439882c518828c2),(1,p 0x216cc62c63145ca4a04a4e44731431882c418820c2)] ?_
  decide +kernel

theorem step83112 : Forces 17 181 15 [1,3,0,9,0,14,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine priced 9997 [(120,p 0x2185062c831464c4a0624e2d262641483c718838c2),(241,p 0x2185062c831464c4a05a4e29262241483c618830c2),(723,p 0x10b66316318a2e525025271e314824418820c2),(121,p 0x85b318b18c51729281e314824418820c2),(361,p 0x6318)] ?_
  decide +kernel

theorem step83113 : Forces 17 181 15 [1,3,0,9,0,0,10,12,14,6,11,0,0,8,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c28316358a18c48c620aa6394834618830c2),(1,p 0x861398b1ac50c6249a2394834518828c2),(2,p 0x42d98c58c62889e294824418820c2)] ?_
  decide +kernel

theorem step83114 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,11,14,0,8,5,2] [] Required := by
  refine priced 9999 [(569,p 0x2141ac20d58e6a8c98940b49caa2414834618830c2),(81,p 0x10a0d60d6acc96940a49c8a239482c518828c2),(163,p 0x84d6b0b94940949c89a294824418820c2),(81,p 0x735a5ca4a079a294824418820c2),(163,p 0x735a5494a079a294824418820c2)] ?_
  decide +kernel

theorem step83115 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,11,0,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67778 : Forces 17 181 14 [1,3,0,9,0,0,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step83109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83110⟩, True.intro⟩, step83111⟩, step83112⟩, True.intro⟩, True.intro⟩, step83113⟩, True.intro⟩, True.intro⟩, step83114⟩, step83115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47078 : Forces 17 181 13 [1,3,0,9,0,0,10,12,0,6,11,0,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67778
  decide +kernel

theorem step47079 : Forces 17 181 13 [1,3,0,9,0,0,10,0,12,6,11,0,0,8,5,2] [] Required := by
  refine priced 10000 [(291,p 0x430a0c590628731264c41cbaa49483c718838c2),(33,p 0x4309ac58d62863125cb41c99e39482c518828c2),(129,p 0x42f9ac58c62863125ca41c89e39482c518828c2),(291,p 0x216cc62c631454941c79e314824418820c2),(389,p 0x216cc62c631454841c79a294824418820c2),(97,p 0xc630421034529418c6)] ?_
  decide +kernel

theorem step47080 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,11,12,0,8,5,2] [] Required := by
  refine priced 10003 [(212,p 0x42835841ab20d51b64c41cba641483c718838c2),(63,p 0x42835841ab20d51b64c41caa641483c718838c2),(213,p 0x42835841ab20d51b64c41caa2394834618830c2),(12,p 0x42835839ab1ad51964b41c9a2394834518828c2),(100,p 0x42835835ab1ad5195ca41c8a239482c518828c2),(575,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step47081 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,11,0,12,8,5,2] [] Required := by
  refine priced 9998 [(185,p 0x21418b20c51b5cb41caa241483c718838c2),(185,p 0x21398b1ac5195cb41c9a2394834518828c2),(93,p 0x21398b1ac5195ca41c9a2394834518828c2),(185,p 0x21398b1ac5195ca41c9a239482c518828c2),(93,p 0x1b318b18c51754941c89e314824418820c2),(278,p 0x1b318b18c51754941c89e294824418820c2),(92,p 0xd98c59754941c89e294824418820c2)] ?_
  decide +kernel

theorem step25508 : Forces 17 181 12 [1,3,0,9,0,0,10,0,0,6,11,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step47074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47075⟩, True.intro⟩, step47076⟩, step47077⟩, True.intro⟩, step47078⟩, step47079⟩, True.intro⟩, True.intro⟩, step47080⟩, step47081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47082 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,0,11,0,8,5,2] [12] Required := by
  refine priced 282 [(4,p 0x8506b109ab51964b41caa6394834618830c2),(4,p 0x8506b109ab5195cb41caa2394834618830c2),(12,p 0x8506b0e9ab5195ca41c9a2394834518828c2),(8,p 0x84d6b0c98b51754941c89e294824418820c2),(4,p 0x35ad325ad455121071e314a1c318818c2),(2,p 0x35ad16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step47083 : Forces 17 181 13 [1,3,12,9,0,0,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine collision 1 3 13 16 15 ?_
  decide +kernel

theorem step47084 : Forces 17 181 13 [1,3,0,9,12,0,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0x4283588505a8db2620e54a31441883c718838c2),(548,p 0x42835874d5a8cae520e4c8314398834518828c2),(89,p 0x427b5864c5a8cae520e44831439882c518828c2),(15,p 0x42735864c5a8cae520e44731431882c518828c2),(89,p 0x42735864c5a8caa520e44731431882c518828c2),(74,p 0x35ad3262d455321071e318a24418820c2)] ?_
  decide +kernel

theorem step83116 : Forces 17 181 15 [1,3,0,9,0,12,10,0,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290626394834618830c2),(4,p 0x42835884d5a8cae5a0e290622394834618830c2),(12,p 0x42835874d5a8cae520e250622394834518828c2),(8,p 0x426b5864c5a8baa4a0e21061e294824418820c2),(4,p 0xd6b4c96b51544841c314a1c318818c2),(2,p 0xd6b45ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step83117 : Forces 17 181 15 [1,3,14,9,0,12,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c8420294a)] ?_
  decide +kernel

theorem step83118 : Forces 17 181 15 [1,3,0,9,14,12,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x10a0d61d356a32b948389418420a34518828c2),(1,p 0x10a0d61b316a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step131121 : Forces 17 181 17 [1,3,0,9,0,12,10,14,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131122 : Forces 17 181 17 [1,3,16,9,0,12,10,14,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(341,p 0x10a0d61b356a325a5029271493111ca40c51862883142),(682,p 0x84d6b0c98b51529281a2948),(113,p 0x84d6b0c98b51525281a2948),(682,p 0x74d6b0c96b51525281a2948),(568,p 0xd6b4c96b50a4a4314a)] ?_
  decide +kernel

theorem step131123 : Forces 17 181 17 [1,3,0,9,16,12,10,14,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131124 : Forces 17 181 17 [1,3,0,9,0,12,10,14,16,6,0,11,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131125 : Forces 17 181 17 [1,3,0,9,0,12,10,14,0,6,16,11,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step131126 : Forces 17 181 17 [1,3,0,9,0,12,10,14,0,6,0,11,16,8,5,2] [] Required := by
  refine collision 6 8 12 14 24 ?_
  decide +kernel

theorem step104261 : Forces 17 181 16 [1,3,0,9,0,12,10,14,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131122⟩, True.intro⟩, step131123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131124⟩, True.intro⟩, step131125⟩, True.intro⟩, step131126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83119 : Forces 17 181 15 [1,3,0,9,0,12,10,14,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104261
  decide +kernel

theorem step83120 : Forces 17 181 15 [1,3,0,9,0,12,10,0,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x2141ac3662d431692e520e25061e39482c518828c2),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step83121 : Forces 17 181 15 [1,3,0,9,0,12,10,0,0,6,14,11,0,8,5,2] [] Required := by
  refine priced 9995 [(426,p 0x2141ac20d5906a8db2620e2d062641483c718838c2),(55,p 0x2141ac20d5906a8db25a0e29062241483c718838c2),(297,p 0x84d6b0baa420e21061a294824418820c2),(166,p 0x735a55321071a294824418820c2)] ?_
  decide +kernel

theorem step83122 : Forces 17 181 15 [1,3,0,9,0,12,10,0,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step67779 : Forces 17 181 14 [1,3,0,9,0,12,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83117⟩, True.intro⟩, step83118⟩, True.intro⟩, True.intro⟩, step83119⟩, step83120⟩, True.intro⟩, step83121⟩, True.intro⟩, step83122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47085 : Forces 17 181 13 [1,3,0,9,0,12,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67779
  decide +kernel

theorem step83123 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,0,11,0,8,5,2] [14] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98940b49caa6394834618830c2),(4,p 0x42835884d5a8c96940b49caa2394834618830c2),(12,p 0x42835874d5a8c96940a49c9a2394834518828c2),(8,p 0x426b5864c5a8b94940949c89e294824418820c2),(4,p 0x35ad325ad429291e314a1c318818c2),(2,p 0xd6b45ad625291a294a1c318818c2)] ?_
  decide +kernel

theorem step83124 : Forces 17 181 15 [1,3,14,9,0,0,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 9999 [(333,p 0x2141ac366ad464b4a0524e4d118a40a51852882942),(500,p 0x2141ac3662d45ca4a0524e45118a40a51852882942),(167,p 0x1d35ac3262d45494a079a2948),(1000,p 0x35ad2e5ad429291e294a),(667,p 0x35ad2e5ad425291e294a)] ?_
  decide +kernel

theorem step83125 : Forces 17 181 15 [1,3,0,9,14,0,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0x2141ac3a6ad464b4a0524e4c8314398834518828c2),(351,p 0x2141ac3662d464b4a0524e4c831439882c518828c2),(176,p 0x2139ac3262d45ca4a0524e44731439882c518828c2),(351,p 0xb5ac318c)] ?_
  decide +kernel

theorem step131127 : Forces 17 181 17 [1,3,0,9,0,14,10,12,0,6,0,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292626394834618830c2),(4,p 0x2141ac426ad464b4a05a4e292622394834618830c2),(12,p 0x2141ac3a6ad464b4a0524e252622394834518828c2),(8,p 0x109ad619316a2e525025271e294824418820c2),(4,p 0xd6b4c96b50a4a4314a1c318818c2),(2,p 0x35ad16b5894a4294a1c318818c2)] ?_
  decide +kernel

theorem step131128 : Forces 17 181 17 [1,3,16,9,0,14,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 10002 [(667,p 0x84e6b0c98b517292814938f18a40a51852882942),(666,p 0x84d6b0c98b51529281a2948),(1334,p 0x39ad325ad42929162948)] ?_
  decide +kernel

theorem step131129 : Forces 17 181 17 [1,3,0,9,16,14,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine priced 20 [(1,p 0x42835874d5a8c96940a49c4a4c34518828c2),(1,p 0x4283586cc5a8c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step131130 : Forces 17 181 17 [1,3,0,9,0,14,10,12,16,6,0,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131131 : Forces 17 181 17 [1,3,0,9,0,14,10,12,0,6,16,11,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step131132 : Forces 17 181 17 [1,3,0,9,0,14,10,12,0,6,0,11,16,8,5,2] [] Required := by
  refine collision 5 7 12 14 24 ?_
  decide +kernel

theorem step104262 : Forces 17 181 16 [1,3,0,9,0,14,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131128⟩, True.intro⟩, step131129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131130⟩, True.intro⟩, step131131⟩, True.intro⟩, step131132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83126 : Forces 17 181 15 [1,3,0,9,0,14,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104262
  decide +kernel

theorem step83127 : Forces 17 181 15 [1,3,0,9,0,0,10,12,14,6,0,11,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0d61d356a18b48b5a0aa2394834518828c2),(1,p 0x10a0d61b316a18b48b5a09a239482c518828c2),(1,p 0x84d6b0c98b50b5a489e294824418820c2)] ?_
  decide +kernel

theorem step131133 : Forces 17 181 17 [1,3,0,9,0,0,10,12,0,6,14,11,0,8,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49caa6394834618830c2),(4,p 0x2141ac20d58d6a8c96940b49caa2394834618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c9a2394834518828c2),(8,p 0x84d6b0b94940949c89e294824418820c2),(4,p 0x6b5a29291e314a1c318818c2),(2,p 0x6b5a25291a294a1c318818c2)] ?_
  decide +kernel

theorem step131134 : Forces 17 181 17 [1,3,16,9,0,0,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step131135 : Forces 17 181 17 [1,3,0,9,16,0,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step157102 : Forces 17 181 18 [1,3,0,9,0,16,10,12,0,6,14,11,0,8,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step157103 : Forces 17 181 18 [1,3,17,9,0,16,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step157104 : Forces 17 181 18 [1,3,0,9,17,16,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step157105 : Forces 17 181 18 [1,3,0,9,0,16,10,12,17,6,14,11,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x8506b0735635aa22394834518828c2),(139,p 0x2135ac1e294824418820c2),(139,p 0x35ad16294824418820c2)] ?_
  decide +kernel

theorem step157106 : Forces 17 181 18 [1,3,0,9,0,16,10,12,0,6,14,11,17,8,5,2] [] Required := by
  refine collision 10 12 12 14 25 ?_
  decide +kernel

theorem step131136 : Forces 17 181 17 [1,3,0,9,0,16,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step157102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157103⟩, True.intro⟩, step157104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157105⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157106⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131137 : Forces 17 181 17 [1,3,0,9,0,0,10,12,16,6,14,11,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step131138 : Forces 17 181 17 [1,3,0,9,0,0,10,12,0,6,14,11,16,8,5,2] [] Required := by
  refine collision 9 12 12 16 31 ?_
  decide +kernel

theorem step104263 : Forces 17 181 16 [1,3,0,9,0,0,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step131133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131134⟩, True.intro⟩, step131135⟩, step131136⟩, True.intro⟩, True.intro⟩, step131137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83128 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,14,11,0,8,5,2] [] Required := by
  refine advance 13 16 ?_ step104263
  decide +kernel

theorem step83129 : Forces 17 181 15 [1,3,0,9,0,0,10,12,0,6,0,11,14,8,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step67780 : Forces 17 181 14 [1,3,0,9,0,0,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step83123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83124⟩, True.intro⟩, step83125⟩, step83126⟩, True.intro⟩, True.intro⟩, step83127⟩, True.intro⟩, step83128⟩, True.intro⟩, step83129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47086 : Forces 17 181 13 [1,3,0,9,0,0,10,12,0,6,0,11,0,8,5,2] [] Required := by
  refine advance 13 15 ?_ step67780
  decide +kernel

theorem step47087 : Forces 17 181 13 [1,3,0,9,0,0,10,0,12,6,0,11,0,8,5,2] [] Required := by
  refine priced 10000 [(556,p 0x4283586cd5a862d25ca41c99e39482c518828c2),(555,p 0x427b586cc5a862d25ca41c99e39482c518828c2),(556,p 0xb5ac318c),(555,p 0x318c)] ?_
  decide +kernel

theorem step47088 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,12,11,0,8,5,2] [] Required := by
  refine priced 10003 [(212,p 0x42835841ab20d51b64c41cba641483c718838c2),(63,p 0x42835841ab20d51b64c41caa641483c718838c2),(213,p 0x42835841ab20d51b64c41caa2394834618830c2),(12,p 0x42835839ab1ad51964b41c9a2394834518828c2),(100,p 0x42835835ab1ad5195ca41c8a239482c518828c2),(575,p 0x1ad69544841c796294824318818c2)] ?_
  decide +kernel

theorem step47089 : Forces 17 181 13 [1,3,0,9,0,0,10,0,0,6,0,11,12,8,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51964b41caa6394834618830c2),(4,p 0x109ab5195cb41caa2394834618830c2),(12,p 0xe9ab5195ca41c9a2394834518828c2),(8,p 0xc98b51754941c89e294824418820c2),(4,p 0x325ad455121071e314a1c318818c2),(2,p 0x16b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step25509 : Forces 17 181 12 [1,3,0,9,0,0,10,0,0,6,0,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step47082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47083⟩, True.intro⟩, step47084⟩, step47085⟩, True.intro⟩, step47086⟩, step47087⟩, True.intro⟩, step47088⟩, True.intro⟩, step47089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25510 : Forces 17 181 12 [1,3,0,9,0,0,10,0,0,6,0,0,11,8,5,2] [] Required := by
  refine priced 9999 [(119,p 0x430a0b51b5cb41caa641483c718838c2),(30,p 0x430a0b5195cb41caa2414834518828c2),(478,p 0x42e9ab5195ca41c9a2394834518828c2),(30,p 0x42e9ab5195ca41c9a239482c518828c2),(477,p 0x36c98b51754941c89e294824418820c2),(30,p 0x5ad625291a294a)] ?_
  decide +kernel

theorem step10377 : Forces 17 181 11 [1,3,0,9,0,0,10,0,0,6,0,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step25502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25503⟩, True.intro⟩, step25504⟩, step25505⟩, True.intro⟩, step25506⟩, step25507⟩, True.intro⟩, step25508⟩, step25509⟩, step25510⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181

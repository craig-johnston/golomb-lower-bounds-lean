import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87730 : Forces 17 181 15 [1,3,0,0,12,8,0,10,0,9,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step87731 : Forces 17 181 15 [1,3,14,0,12,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step87732 : Forces 17 181 15 [1,3,0,14,12,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x430c26ad464b4a0a94730939441c834618830c2),(277,p 0x430ba62d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step87733 : Forces 17 181 15 [1,3,0,0,12,8,14,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(500,p 0x430c272d464b4a05a4e292612929134618830c2),(167,p 0x430be6ad464b4a05a4e292612929134618830c2),(333,p 0x7595cb5a8a9294091c318818c2),(333,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step108065 : Forces 17 181 16 [1,3,0,0,12,8,0,10,14,9,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316918b41728e612728f34618830c2),(4,p 0x430c26ad4316916b41728e610728f34618830c2),(12,p 0x430ba6ad4316916b41524e610728f34518828c2),(8,p 0x216d9316a16b49320e60e728b24418820c2),(4,p 0x6d964b5a888e73091c318818c2),(2,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step108066 : Forces 17 181 16 [1,3,15,0,12,8,0,10,14,9,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b58739c2108)] ?_
  decide +kernel

theorem step108067 : Forces 17 181 16 [1,3,0,15,12,8,0,10,14,9,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(370,p 0x21861396a18b48c5a0a94730939441c834618830c2),(186,p 0x2185d356a18b48b5a0a92730839439c834618830c2),(555,p 0x85b64c5a85ad24c839839ca24418820c2)] ?_
  decide +kernel

theorem step108068 : Forces 17 181 16 [1,3,0,0,12,8,15,10,14,9,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step108069 : Forces 17 181 16 [1,3,0,0,12,8,0,10,14,9,15,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step136151 : Forces 17 181 17 [1,3,0,0,12,8,0,10,14,9,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136152 : Forces 17 181 17 [1,3,16,0,12,8,0,10,14,9,0,15,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step136153 : Forces 17 181 17 [1,3,0,16,12,8,0,10,14,9,0,15,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(277,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step136154 : Forces 17 181 17 [1,3,0,0,12,8,16,10,14,9,0,15,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step136155 : Forces 17 181 17 [1,3,0,0,12,8,0,10,14,9,16,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x42835841ab1ad51728e612728f34618830c2),(370,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step136156 : Forces 17 181 17 [1,3,0,0,12,8,0,10,14,9,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d4316918b41728e612728f34618830c2),(51,p 0x426ad4316916b41728e610728f34618830c2),(100,p 0x3e62d4316916b41724e610728f34518828c2),(244,p 0x3a62d4316916b41524e610728f34518828c2),(99,p 0x3a62d4316916b41524e610728f2c518828c2),(300,p 0x19316a16b49320e60e728d24418820c2),(191,p 0x64b5a888e730b24318818c2),(8,p 0x64b5a888e730b1c318818c2),(144,p 0x64b5a888e73091c318818c2),(78,p 0x2d6b0e73891c318818c2),(27,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step108070 : Forces 17 181 16 [1,3,0,0,12,8,0,10,14,9,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136152⟩, step136153⟩, True.intro⟩, True.intro⟩, step136154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136155⟩, True.intro⟩, step136156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108071 : Forces 17 181 16 [1,3,0,0,12,8,0,10,14,9,0,0,15,6,5,2] [] Required := by
  refine priced 10002 [(377,p 0x10c26ad4316918b41728e612728f34618830c2),(378,p 0x10ba6ad4316916b41524e610728f34518828c2),(377,p 0x195cb5a888e730b1c318818c2),(189,p 0x192d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step87734 : Forces 17 181 15 [1,3,0,0,12,8,0,10,14,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108066⟩, step108067⟩, True.intro⟩, True.intro⟩, step108068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108069⟩, step108070⟩, step108071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108072 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step108073 : Forces 17 181 16 [1,3,15,0,12,8,0,10,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step108074 : Forces 17 181 16 [1,3,0,15,12,8,0,10,0,9,14,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step108075 : Forces 17 181 16 [1,3,0,0,12,8,15,10,0,9,14,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step108076 : Forces 17 181 16 [1,3,0,0,12,8,0,10,15,9,14,0,0,6,5,2] [] Required := by
  refine priced 10000 [(590,p 0x2185062c7314318918c41728e612729134618830c2),(177,p 0x42d98c59120e60e728d24418820c2),(59,p 0x84c63088e730b1c318818c2),(59,p 0x74c63088e73091c318818c2),(501,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step108077 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step108078 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,14,0,15,6,5,2] [] Required := by
  refine priced 10002 [(227,p 0x10a0c58e628c96941728e612729134618830c2),(455,p 0x10a0c58d628c96941724e610728f34618830c2),(303,p 0x3263165494a088e730b1c318818c2),(303,p 0x18c60a4a488e73091c318818c2)] ?_
  decide +kernel

theorem step87735 : Forces 17 181 15 [1,3,0,0,12,8,0,10,0,9,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108073⟩, step108074⟩, True.intro⟩, True.intro⟩, step108075⟩, True.intro⟩, step108076⟩, True.intro⟩, True.intro⟩, step108077⟩, step108078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108079 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step108080 : Forces 17 181 16 [1,3,15,0,12,8,0,10,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step108081 : Forces 17 181 16 [1,3,0,15,12,8,0,10,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 9997 [(417,p 0x2141ac426ad464c4a0a94730839441c834618830c2),(416,p 0x2141ac3a6ad464b4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step108082 : Forces 17 181 16 [1,3,0,0,12,8,15,10,0,9,0,14,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac4272d464c4a05a4e292612929134618830c2),(334,p 0x2141ac426ad464b4a0524e292612929134618830c2),(333,p 0x735a5cb5a8a9294091c318818c2),(333,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step136157 : Forces 17 181 17 [1,3,0,0,12,8,0,10,15,9,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step136158 : Forces 17 181 17 [1,3,16,0,12,8,0,10,15,9,0,14,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step136159 : Forces 17 181 17 [1,3,0,16,12,8,0,10,15,9,0,14,0,6,5,2] [] Required := by
  refine priced 9998 [(556,p 0x10a0d621356a18b48c5a0a94730939439c834618830c2),(277,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step136160 : Forces 17 181 17 [1,3,0,0,12,8,16,10,15,9,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step136161 : Forces 17 181 17 [1,3,0,0,12,8,0,10,15,9,16,14,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step136162 : Forces 17 181 17 [1,3,0,0,12,8,0,10,15,9,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d4316918b41728e612728f34618830c2),(51,p 0x426ad4316916b41728e610728f34618830c2),(100,p 0x3e62d4316916b41724e610728f34518828c2),(244,p 0x3a62d4316916b41524e610728f34518828c2),(99,p 0x3a62d4316916b41524e610728f2c518828c2),(300,p 0x19316a16b49320e60e728d24418820c2),(191,p 0x64b5a888e730b24318818c2),(8,p 0x64b5a888e730b1c318818c2),(144,p 0x64b5a888e73091c318818c2),(78,p 0x2d6b0e73891c318818c2),(27,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step108083 : Forces 17 181 16 [1,3,0,0,12,8,0,10,15,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136158⟩, step136159⟩, True.intro⟩, True.intro⟩, step136160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136161⟩, True.intro⟩, step136162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108084 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step108085 : Forces 17 181 16 [1,3,0,0,12,8,0,10,0,9,0,14,15,6,5,2] [] Required := by
  refine priced 1000003 [(8403,p 0x8505a8d9894172ce61472913c718838c2),(14006,p 0x84d5a8c98941728e612728f34618830c2),(16807,p 0x84d5a8c98941528e610728f34618830c2),(8403,p 0x84d5a8c96941528e610728f34618830c2),(11205,p 0x7cd5a8c96941528e610728f34618830c2),(2801,p 0x64c5a8b94941324e60e728d24418820c2),(1400,p 0x64c5a8b94941320e60e728d24418820c2),(30813,p 0x64c5a8b94941320e60e728b24418820c2),(4201,p 0x325ad45494a0890730924318818c2),(4202,p 0x16b58a4a478e73091c318818c2),(9804,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step87736 : Forces 17 181 15 [1,3,0,0,12,8,0,10,0,9,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108080⟩, step108081⟩, True.intro⟩, True.intro⟩, step108082⟩, True.intro⟩, step108083⟩, True.intro⟩, step108084⟩, True.intro⟩, step108085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87737 : Forces 17 181 15 [1,3,0,0,12,8,0,10,0,9,0,0,14,6,5,2] [] Required := by
  refine collision 4 6 12 14 20 ?_
  decide +kernel

theorem step71345 : Forces 17 181 14 [1,3,0,0,12,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87731⟩, step87732⟩, True.intro⟩, True.intro⟩, step87733⟩, True.intro⟩, step87734⟩, True.intro⟩, step87735⟩, step87736⟩, step87737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52472 : Forces 17 181 13 [1,3,0,0,12,8,0,10,0,9,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71345
  decide +kernel

theorem step52473 : Forces 17 181 13 [1,3,0,0,0,8,12,10,0,9,0,0,0,6,5,2] [] Required := by
  refine priced 9999 [(255,p 0x8618505a8c98940b49c5a4c5513c718838c2),(51,p 0x8618505a8c98940b49c5a4c4d13c618830c2),(612,p 0x42eb262d45ca4a04a4e3cd24418820c2),(153,p 0x42eb262d454a4a04a4e3cd24418820c2),(205,p 0x1d6592d6a2a4a503491c318818c2),(102,p 0x6d95cb5a84a522c91c318818c2),(459,p 0x6318)] ?_
  decide +kernel

theorem step52474 : Forces 17 181 13 [1,3,0,0,0,8,0,10,12,9,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(444,p 0x86184d5a862d231682e51cc4cf34618830c2),(667,p 0x42eb262d42d692641cc3cd24418820c2),(222,p 0x6d95cb5a839ce3491c318818c2)] ?_
  decide +kernel

theorem step87738 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step87739 : Forces 17 181 15 [1,3,14,0,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step87740 : Forces 17 181 15 [1,3,0,14,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c58e628c98941728e622414834618830c2),(416,p 0x42d98c58c628b94941320e61e314824418820c2),(417,p 0x42d98c58c628b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step87741 : Forces 17 181 15 [1,3,0,0,14,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(175,p 0x430a0c58f628c98941728e612729134618830c2),(351,p 0x430a0c58e628c98941728e612729134618830c2),(351,p 0x42d98c58c628b94941120e60e728d24418820c2),(176,p 0x3a63185494a088e73091c318818c2),(351,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step108086 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step108087 : Forces 17 181 16 [1,3,15,0,0,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step108088 : Forces 17 181 16 [1,3,0,15,0,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10000 [(345,p 0x2185062c731464c4a05a4e292626414834618830c2),(460,p 0x10ba6316318a2e525025271e314824418820c2),(459,p 0x85b318b18c51729281e314824418820c2),(115,p 0xd98c6094a4314a1c318818c2)] ?_
  decide +kernel

theorem step108089 : Forces 17 181 16 [1,3,0,0,15,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine priced 10002 [(317,p 0x2185062c731464c4a05a4e292612929134618830c2),(318,p 0x2185062c731464b4a05a4e292612929134618830c2),(317,p 0x74c630a92940b1c318818c2),(477,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step108090 : Forces 17 181 16 [1,3,0,0,0,8,14,10,15,9,12,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step136163 : Forces 17 181 17 [1,3,0,0,0,8,14,10,0,9,12,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step136164 : Forces 17 181 17 [1,3,16,0,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step160464 : Forces 17 181 18 [1,3,0,16,0,8,14,10,0,9,12,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160465 : Forces 17 181 18 [1,3,17,16,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 36 ?_
  decide +kernel

theorem step160466 : Forces 17 181 18 [1,3,0,16,17,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine priced 9997 [(571,p 0x42835841ab20d519312816938b4984a4a3c618830c2),(572,p 0xd6b452521c318818c2),(286,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step160467 : Forces 17 181 18 [1,3,0,16,0,8,14,10,17,9,12,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step160468 : Forces 17 181 18 [1,3,0,16,0,8,14,10,0,9,12,15,17,6,5,2] [] Required := by
  refine collision 5 8 11 13 32 ?_
  decide +kernel

theorem step136165 : Forces 17 181 17 [1,3,0,16,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step160464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160465⟩, True.intro⟩, step160466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160467⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136166 : Forces 17 181 17 [1,3,0,0,16,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step136167 : Forces 17 181 17 [1,3,0,0,0,8,14,10,16,9,12,15,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d5906a86b524d134618830c2),(159,p 0x426b583cb24418820c2),(1111,p 0x6b5a3491c318818c2)] ?_
  decide +kernel

theorem step136168 : Forces 17 181 17 [1,3,0,0,0,8,14,10,0,9,12,15,16,6,5,2] [] Required := by
  refine collision 10 12 12 15 27 ?_
  decide +kernel

theorem step108091 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,12,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step136163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136164⟩, step136165⟩, step136166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108092 : Forces 17 181 16 [1,3,0,0,0,8,14,10,0,9,12,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step87742 : Forces 17 181 15 [1,3,0,0,0,8,14,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step108086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108087⟩, step108088⟩, step108089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108090⟩, True.intro⟩, True.intro⟩, step108091⟩, step108092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87743 : Forces 17 181 15 [1,3,0,0,0,8,0,10,14,9,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c58e628631231882e51cc4cf34618830c2),(513,p 0x10b66316318a2641cc3cd24418820c2),(256,p 0x6cc63039ce2c91c318818c2)] ?_
  decide +kernel

theorem step108093 : Forces 17 181 16 [1,3,0,0,0,8,0,10,0,9,12,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad51931282e51cc4cf34618830c2),(4,p 0x42835841ab1ad5192d282e51cc44f34618830c2),(12,p 0x42835839ab1ad5192d282a49cc44f34518828c2),(8,p 0x109ad61729282641cc3cb24418820c2),(4,p 0x6b5a29292239cc3491c318818c2),(2,p 0x1ad6894a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step108094 : Forces 17 181 16 [1,3,15,0,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b44a521ce7162108)] ?_
  decide +kernel

theorem step136169 : Forces 17 181 17 [1,3,0,15,0,8,0,10,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98941728e626394834618830c2),(4,p 0x2141ac20d58d6a8c96941728e622394834618830c2),(12,p 0x2141ac1cd58d6a8c96941524e622394834518828c2),(8,p 0x84d6b0b94941320e61e294824418820c2),(4,p 0xd6b45252447398314a1c318818c2),(2,p 0x35ad12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step136170 : Forces 17 181 17 [1,3,16,15,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 35 ?_
  decide +kernel

theorem step136171 : Forces 17 181 17 [1,3,0,15,16,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a0b94730939441c834618830c2)] ?_
  decide +kernel

theorem step136172 : Forces 17 181 17 [1,3,0,15,0,8,16,10,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step136173 : Forces 17 181 17 [1,3,0,15,0,8,0,10,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136174 : Forces 17 181 17 [1,3,0,15,0,8,0,10,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98941728e626394834618830c2),(4,p 0xc96941728e622394834618830c2),(12,p 0xc96941524e622394834518828c2),(8,p 0xb94941320e61e294824418820c2),(4,p 0x5252447398314a1c318818c2),(2,p 0x12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step108095 : Forces 17 181 16 [1,3,0,15,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136170⟩, True.intro⟩, step136171⟩, True.intro⟩, step136172⟩, True.intro⟩, step136173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108096 : Forces 17 181 16 [1,3,0,0,15,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x2141ac20d5906a8c98941728e612729134618830c2),(334,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x25290e73891c318818c2)] ?_
  decide +kernel

theorem step136175 : Forces 17 181 17 [1,3,0,0,0,8,15,10,0,9,12,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c98940b49c524c4cf34618830c2),(4,p 0x2141ac20d58d6a8c96940b49c524c44f34618830c2),(12,p 0x2141ac1cd58d6a8c96940a49c4a4c44f34518828c2),(8,p 0x426b585ca4a04a4e3cb24418820c2),(4,p 0xd6b452523491c318818c2),(2,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step136176 : Forces 17 181 17 [1,3,16,0,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2529162108)] ?_
  decide +kernel

theorem step160469 : Forces 17 181 18 [1,3,0,16,0,8,15,10,0,9,12,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464c4a05a4e292626394834618830c2),(4,p 0x10a0d6106ac6b5464b4a05a4e292622394834618830c2),(12,p 0x10a0d60e6ac6b5464b4a0524e252622394834518828c2),(8,p 0x2135ac2e525025271e294824418820c2),(4,p 0x1ad68a4a4314a1c318818c2),(2,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step160470 : Forces 17 181 18 [1,3,17,16,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step160471 : Forces 17 181 18 [1,3,0,16,17,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 25 ?_
  decide +kernel

theorem step160472 : Forces 17 181 18 [1,3,0,16,0,8,15,10,17,9,12,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step160473 : Forces 17 181 18 [1,3,0,16,0,8,15,10,0,9,12,14,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step136177 : Forces 17 181 17 [1,3,0,16,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step160469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160470⟩, True.intro⟩, step160471⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136178 : Forces 17 181 17 [1,3,0,0,16,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2)] ?_
  decide +kernel

theorem step136179 : Forces 17 181 17 [1,3,0,0,0,8,15,10,16,9,12,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step136180 : Forces 17 181 17 [1,3,0,0,0,8,15,10,0,9,12,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xc98940b49c524c4cf34618830c2),(4,p 0xc96940b49c524c44f34618830c2),(12,p 0xc96940a49c4a4c44f34518828c2),(8,p 0x5ca4a04a4e3cb24418820c2),(4,p 0x52523491c318818c2),(2,p 0x4a522c91c318818c2)] ?_
  decide +kernel

theorem step108097 : Forces 17 181 16 [1,3,0,0,0,8,15,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step136175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136176⟩, step136177⟩, step136178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108098 : Forces 17 181 16 [1,3,0,0,0,8,0,10,15,9,12,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x8506b0835639aa2e51cc44f34618830c2),(666,p 0x35ad2239cc3491c318818c2)] ?_
  decide +kernel

theorem step108099 : Forces 17 181 16 [1,3,0,0,0,8,0,10,0,9,12,14,15,6,5,2] [] Required := by
  refine collision 10 12 12 15 26 ?_
  decide +kernel

theorem step87744 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,12,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step108093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108094⟩, step108095⟩, step108096⟩, True.intro⟩, step108097⟩, True.intro⟩, step108098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108099⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87745 : Forces 17 181 15 [1,3,0,0,0,8,0,10,0,9,12,0,14,6,5,2] [] Required := by
  refine priced 10003 [(243,p 0x21418b20c51931282e51cc4d134618830c2),(81,p 0x21418b1cc5192d282a51cc44f34618830c2),(405,p 0x21358b18c5172d282641cc3cd2c418820c2),(405,p 0xc98c59525282239cc34b1c318818c2),(283,p 0x18c61525282239cc34b1c318818c2),(405,p 0x631829292239cc3491c318818c2)] ?_
  decide +kernel

theorem step71346 : Forces 17 181 14 [1,3,0,0,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step87738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87739⟩, step87740⟩, step87741⟩, True.intro⟩, step87742⟩, True.intro⟩, step87743⟩, True.intro⟩, True.intro⟩, step87744⟩, step87745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52475 : Forces 17 181 13 [1,3,0,0,0,8,0,10,0,9,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71346
  decide +kernel

end Pure17L181

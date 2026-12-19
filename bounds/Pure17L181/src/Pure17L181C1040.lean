import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89530 : Forces 17 181 15 [1,3,0,0,12,9,0,10,0,8,0,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x86184d5a8c98941728e612728f34618830c2),(4,p 0x86184d5a8c96941728e610728f34618830c2),(12,p 0x86174d5a8c96941524e610728f34518828c2),(8,p 0x85b64c5a8b94941320e60e728b24418820c2),(4,p 0xdb2c96b50a4a488e73091c318818c2),(2,p 0xdb25ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step89531 : Forces 17 181 15 [1,3,14,0,12,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6d92d6b12948739c2108)] ?_
  decide +kernel

theorem step89532 : Forces 17 181 15 [1,3,0,14,12,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 10004 [(385,p 0x430c272d464c4a0b94730939441c834618830c2),(256,p 0x430ba62d464b4a0a92730839439c834618830c2),(128,p 0x21759316a2e52504c839839ca24418820c2),(257,p 0x216d9316a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step111740 : Forces 17 181 16 [1,3,0,0,12,9,14,10,0,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad464c4a05a4e292612928f34618830c2),(4,p 0x21861356a325a502d2714930f34618830c2),(12,p 0x2185d356a325a50292712930f34518828c2),(8,p 0x10b6c98b517292812938b24418820c2),(4,p 0x1b6592d6a1494891c318818c2),(2,p 0x6d92d6b1294891c318818c2)] ?_
  decide +kernel

theorem step111741 : Forces 17 181 16 [1,3,15,0,12,9,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b5894a42108)] ?_
  decide +kernel

theorem step111742 : Forces 17 181 16 [1,3,0,15,12,9,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 34 [(1,p 0x10c309ab519312816938a4984a4a34618830c2),(1,p 0x86184d5a8c96940b49c524c34618830c2),(1,p 0x86164c5a8b94940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step111743 : Forces 17 181 16 [1,3,0,0,12,9,14,10,15,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step111744 : Forces 17 181 16 [1,3,0,0,12,9,14,10,0,8,15,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141179 : Forces 17 181 17 [1,3,0,0,12,9,14,10,0,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141180 : Forces 17 181 17 [1,3,16,0,12,9,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835864c5a8b94940a49c68a41852082902),(1,p 0xe6b4b96b50a4a42108),(1,p 0xd6b4b96b50a4a42108)] ?_
  decide +kernel

theorem step141181 : Forces 17 181 17 [1,3,0,16,12,9,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine priced 21 [(1,p 0x8506b109eb519312816938a498524a3c718838c2),(1,p 0x2139ac3262d45ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step141182 : Forces 17 181 17 [1,3,0,0,12,9,14,10,16,8,0,15,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step141183 : Forces 17 181 17 [1,3,0,0,12,9,14,10,0,8,16,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step141184 : Forces 17 181 17 [1,3,0,0,12,9,14,10,0,8,0,15,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d464c4a05a4e292612928f34618830c2),(51,p 0x21356a325a502d2714930f34618830c2),(100,p 0x1f316a325a502d2712930f34518828c2),(244,p 0x1d316a325a50292712930f34518828c2),(99,p 0x1d316a325a50292712930f2c518828c2),(300,p 0xc98b517292812938d24418820c2),(191,p 0x64b5a8a92940b24318818c2),(4,p 0x64b5a8a92940b1c318818c2),(4,p 0x192d6a14948b1c318818c2),(144,p 0x192d6a1494891c318818c2),(78,p 0x2d6b1294891c318818c2),(27,p 0x5ad625291218c6)] ?_
  decide +kernel

theorem step111745 : Forces 17 181 16 [1,3,0,0,12,9,14,10,0,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141180⟩, step141181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141182⟩, True.intro⟩, step141183⟩, True.intro⟩, step141184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111746 : Forces 17 181 16 [1,3,0,0,12,9,14,10,0,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89533 : Forces 17 181 15 [1,3,0,0,12,9,14,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111741⟩, step111742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111743⟩, True.intro⟩, step111744⟩, step111745⟩, step111746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111747 : Forces 17 181 16 [1,3,0,0,12,9,0,10,14,8,0,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430c26ad4316918b41728e612728f34618830c2),(4,p 0x430c26ad4316916b41728e610728f34618830c2),(12,p 0x430ba6ad4316916b41524e610728f34518828c2),(8,p 0x216d9316a16b49320e60e728b24418820c2),(4,p 0x6d964b5a888e73091c318818c2),(2,p 0x6d92d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111748 : Forces 17 181 16 [1,3,15,0,12,9,0,10,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36c96b58739c2108)] ?_
  decide +kernel

theorem step111749 : Forces 17 181 16 [1,3,0,15,12,9,0,10,14,8,0,0,0,6,5,2] [] Required := by
  refine priced 10002 [(333,p 0x21861396a18b48c5a0b94730939441c834618830c2),(334,p 0x2185d356a18b48b5a0a92730839439c834618830c2),(333,p 0x85b64c5a85ad24c839839ca24418820c2)] ?_
  decide +kernel

theorem step111750 : Forces 17 181 16 [1,3,0,0,12,9,15,10,14,8,0,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step111751 : Forces 17 181 16 [1,3,0,0,12,9,0,10,14,8,15,0,0,6,5,2] [] Required := by
  refine priced 10002 [(591,p 0x2185062c7314318918c41728e612729134618830c2),(168,p 0x42d98c59120e60e728d24418820c2),(85,p 0x84c63088e730b1c318818c2),(548,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step141185 : Forces 17 181 17 [1,3,0,0,12,9,0,10,14,8,0,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141186 : Forces 17 181 17 [1,3,16,0,12,9,0,10,14,8,0,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step141187 : Forces 17 181 17 [1,3,0,16,12,9,0,10,14,8,0,15,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x10a0d621396a18b48c5a0a94730939441c834618830c2),(416,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step141188 : Forces 17 181 17 [1,3,0,0,12,9,16,10,14,8,0,15,0,6,5,2] [] Required := by
  refine priced 9999 [(392,p 0x42835884e5a862d2316816b39134618830c2),(392,p 0x2141ac3662d4316916b40f2c518828c2),(392,p 0xe6b4b96b5091c318818c2),(197,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step141189 : Forces 17 181 17 [1,3,0,0,12,9,0,10,14,8,16,15,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step141190 : Forces 17 181 17 [1,3,0,0,12,9,0,10,14,8,0,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111752 : Forces 17 181 16 [1,3,0,0,12,9,0,10,14,8,0,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step141185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141186⟩, step141187⟩, True.intro⟩, True.intro⟩, step141188⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141189⟩, True.intro⟩, step141190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111753 : Forces 17 181 16 [1,3,0,0,12,9,0,10,14,8,0,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89534 : Forces 17 181 15 [1,3,0,0,12,9,0,10,14,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111748⟩, step111749⟩, True.intro⟩, True.intro⟩, step111750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111751⟩, step111752⟩, step111753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111754 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,14,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step111755 : Forces 17 181 16 [1,3,15,0,12,9,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step111756 : Forces 17 181 16 [1,3,0,15,12,9,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x2185062c731464c4a0b94730939441c834618830c2),(833,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step111757 : Forces 17 181 16 [1,3,0,0,12,9,15,10,0,8,14,0,0,6,5,2] [] Required := by
  refine priced 10002 [(317,p 0x2185062c731464c4a05a4e292612929134618830c2),(318,p 0x2185062c731464b4a05a4e292612929134618830c2),(317,p 0x74c630a92940b1c318818c2),(477,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step111758 : Forces 17 181 16 [1,3,0,0,12,9,0,10,15,8,14,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c7314318918c41728e612729134618830c2),(277,p 0x85b318b18c51320e60e728d24418820c2),(278,p 0x1d318c0e73891c318818c2),(278,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step111759 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,14,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step111760 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,14,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89535 : Forces 17 181 15 [1,3,0,0,12,9,0,10,0,8,14,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111755⟩, step111756⟩, True.intro⟩, True.intro⟩, step111757⟩, True.intro⟩, step111758⟩, True.intro⟩, True.intro⟩, step111759⟩, step111760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111761 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,0,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111762 : Forces 17 181 16 [1,3,15,0,12,9,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111763 : Forces 17 181 16 [1,3,0,15,12,9,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10005 [(43,p 0x2141ac4272d464c4a0b94730a39441c83c718838c2),(476,p 0x2141ac4272d464c4a0a94730939441c834618830c2),(304,p 0x2141ac3662d464b4a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step141191 : Forces 17 181 17 [1,3,0,0,12,9,15,10,0,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141192 : Forces 17 181 17 [1,3,16,0,12,9,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step141193 : Forces 17 181 17 [1,3,0,16,12,9,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine priced 10002 [(444,p 0x8506b109ab519312816938a4984a4a34618830c2),(223,p 0x42835874c5a8c96940a49c524c34618830c2),(333,p 0x109cd619316a2a525024418820c2)] ?_
  decide +kernel

theorem step141194 : Forces 17 181 17 [1,3,0,0,12,9,15,10,16,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step141195 : Forces 17 181 17 [1,3,0,0,12,9,15,10,0,8,16,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step141196 : Forces 17 181 17 [1,3,0,0,12,9,15,10,0,8,0,14,16,6,5,2] [] Required := by
  refine collision 4 7 11 14 36 ?_
  decide +kernel

theorem step111764 : Forces 17 181 16 [1,3,0,0,12,9,15,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141192⟩, step141193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141194⟩, True.intro⟩, step141195⟩, True.intro⟩, step141196⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141197 : Forces 17 181 17 [1,3,0,0,12,9,0,10,15,8,0,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad4316918b41728e612728f34618830c2),(4,p 0x2141ac426ad4316916b41728e610728f34618830c2),(12,p 0x2141ac3a6ad4316916b41524e610728f34518828c2),(8,p 0x109ad619316a16b49320e60e728b24418820c2),(4,p 0x6b5a64b5a888e73091c318818c2),(2,p 0x6b5a2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step141198 : Forces 17 181 17 [1,3,16,0,12,9,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b58739c2108)] ?_
  decide +kernel

theorem step141199 : Forces 17 181 17 [1,3,0,16,12,9,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine priced 9998 [(417,p 0x10a0d621396a18b48c5a0a94730939441c834618830c2),(416,p 0x10a0d61d316a18b48b5a0a94730839439c834618830c2)] ?_
  decide +kernel

theorem step141200 : Forces 17 181 17 [1,3,0,0,12,9,16,10,15,8,0,14,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step141201 : Forces 17 181 17 [1,3,0,0,12,9,0,10,15,8,16,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd51728e612729134618830c2),(666,p 0x35ad0e73891c318818c2)] ?_
  decide +kernel

theorem step141202 : Forces 17 181 17 [1,3,0,0,12,9,0,10,15,8,0,14,16,6,5,2] [] Required := by
  refine priced 10000 [(148,p 0x4282d4316918b41728e612728f34618830c2),(51,p 0x426ad4316916b41728e610728f34618830c2),(100,p 0x3e62d4316916b41724e610728f34518828c2),(244,p 0x3a62d4316916b41524e610728f34518828c2),(99,p 0x3a62d4316916b41524e610728f2c518828c2),(300,p 0x19316a16b49320e60e728d24418820c2),(191,p 0x64b5a888e730b24318818c2),(8,p 0x64b5a888e730b1c318818c2),(144,p 0x64b5a888e73091c318818c2),(78,p 0x2d6b0e73891c318818c2),(27,p 0x5ad61ce71218c6)] ?_
  decide +kernel

theorem step111765 : Forces 17 181 16 [1,3,0,0,12,9,0,10,15,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step141197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141198⟩, step141199⟩, True.intro⟩, True.intro⟩, step141200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141201⟩, True.intro⟩, step141202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111766 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,15,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58e6a8c98941728e612729134618830c2),(666,p 0x6b5a25290e73891c318818c2)] ?_
  decide +kernel

theorem step111767 : Forces 17 181 16 [1,3,0,0,12,9,0,10,0,8,0,14,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89536 : Forces 17 181 15 [1,3,0,0,12,9,0,10,0,8,0,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111762⟩, step111763⟩, True.intro⟩, True.intro⟩, step111764⟩, True.intro⟩, step111765⟩, True.intro⟩, step111766⟩, True.intro⟩, step111767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89537 : Forces 17 181 15 [1,3,0,0,12,9,0,10,0,8,0,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2184e5a8c96941528e612728f34618830c2),(666,p 0xcae5ad45494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step71570 : Forces 17 181 14 [1,3,0,0,12,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89531⟩, step89532⟩, True.intro⟩, True.intro⟩, step89533⟩, True.intro⟩, step89534⟩, True.intro⟩, step89535⟩, step89536⟩, step89537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53255 : Forces 17 181 13 [1,3,0,0,12,9,0,10,0,8,0,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71570
  decide +kernel

theorem step53256 : Forces 17 181 13 [1,3,0,0,0,9,12,10,0,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x86184e5a8c98940b49c524c4d134618830c2),(741,p 0x42eb262d45ca4a04a4e3cd24418820c2),(370,p 0x6d95cb5a84a523491c318818c2),(371,p 0x6318)] ?_
  decide +kernel

theorem step53257 : Forces 17 181 13 [1,3,0,0,0,9,0,10,12,8,0,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x86184e5a862d231682e51cc4d134618830c2),(741,p 0x42eb262d42d692641cc3cd24418820c2),(370,p 0x6d95cb5a839ce3491c318818c2),(371,p 0x6318)] ?_
  decide +kernel

theorem step89538 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,12,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step89539 : Forces 17 181 15 [1,3,14,0,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step89540 : Forces 17 181 15 [1,3,0,14,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c58e628c98941728e622414834618830c2),(416,p 0x42d98c58c628b94941320e61e314824418820c2),(417,p 0x42d98c58c628b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step111768 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step111769 : Forces 17 181 16 [1,3,15,0,14,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step111770 : Forces 17 181 16 [1,3,0,15,14,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x2185062c7b1464c4a0b94730939441c834618830c2),(334,p 0x10b66316318a2e52504c839839ca24418820c2),(666,p 0x10b66316318a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step111771 : Forces 17 181 16 [1,3,0,0,14,9,15,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c731464c4a05a4e292612929134618830c2),(277,p 0x42d98c58c628b94940d24418820c2),(278,p 0x1d318c1494891c318818c2),(278,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step111772 : Forces 17 181 16 [1,3,0,0,14,9,0,10,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111773 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step111774 : Forces 17 181 16 [1,3,0,0,14,9,0,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0c590628c98941728e612729134618830c2),(769,p 0x63185494a088e730b1c318818c2),(513,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step89541 : Forces 17 181 15 [1,3,0,0,14,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111769⟩, step111770⟩, True.intro⟩, True.intro⟩, step111771⟩, True.intro⟩, step111772⟩, True.intro⟩, True.intro⟩, step111773⟩, step111774⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111775 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,12,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step111776 : Forces 17 181 16 [1,3,15,0,0,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step111777 : Forces 17 181 16 [1,3,0,15,0,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2185062c831464c4a05a4e2d262641483c618830c2),(322,p 0x10b66316318a2e525025271e314824418820c2),(645,p 0x85b318b18c51729281e314824418820c2)] ?_
  decide +kernel

theorem step111778 : Forces 17 181 16 [1,3,0,0,15,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 24 ?_
  decide +kernel

theorem step111779 : Forces 17 181 16 [1,3,0,0,0,9,14,10,15,8,12,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step111780 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,12,15,0,6,5,2] [] Required := by
  refine priced 10007 [(556,p 0x2141ac20d5906a8c98940b49c5a4c4d134618830c2),(555,p 0xd6b452523491c318818c2),(556,p 0xd6b44a522c91c318818c2)] ?_
  decide +kernel

theorem step111781 : Forces 17 181 16 [1,3,0,0,0,9,14,10,0,8,12,0,15,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x10a0c590628d98940b49c5a4c55134618830c2),(334,p 0x19318b2a4a5034b1c318818c2),(1666,p 0x64c62c52523491c318818c2)] ?_
  decide +kernel

theorem step89542 : Forces 17 181 15 [1,3,0,0,0,9,14,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111776⟩, step111777⟩, step111778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111779⟩, True.intro⟩, True.intro⟩, step111780⟩, step111781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89543 : Forces 17 181 15 [1,3,0,0,0,9,0,10,14,8,12,0,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x430a0c5906286b1231882e59cc55134618830c2),(153,p 0x430a0c58f628631231882e59cc4d134618830c2),(305,p 0x430a0c58e628631231882e51cc44f34618830c2),(535,p 0x10b66316318a2641cc3cd24418820c2),(51,p 0x6d9318b2239cc3491c318818c2),(280,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step89544 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,12,14,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x42835841ab20d51931282e59cc4d134618830c2),(136,p 0x42835841ab1ed51931282e51cc45134618830c2),(68,p 0x109ad61729282241cc34b24418820c2),(749,p 0x94a439ce2c91c318818c2),(68,p 0x739c2108)] ?_
  decide +kernel

theorem step89545 : Forces 17 181 15 [1,3,0,0,0,9,0,10,0,8,12,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71571 : Forces 17 181 14 [1,3,0,0,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89539⟩, step89540⟩, step89541⟩, True.intro⟩, step89542⟩, True.intro⟩, step89543⟩, True.intro⟩, True.intro⟩, step89544⟩, step89545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53258 : Forces 17 181 13 [1,3,0,0,0,9,0,10,0,8,12,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71571
  decide +kernel

end Pure17L181

import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78815 : Forces 17 181 15 [1,3,8,0,10,0,6,0,13,0,9,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step78816 : Forces 17 181 15 [1,3,8,14,10,0,6,0,13,0,9,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step78817 : Forces 17 181 15 [1,3,8,0,10,14,6,0,13,0,9,0,0,0,5,2] [] Required := by
  refine priced 10006 [(541,p 0x86185062cd9aa4992d0714830941478e41872083902),(135,p 0x430b6631664b524a92838841858841842082102),(135,p 0x430b663165cb524992838841858841842082102),(946,p 0x3ed98c60a5284210)] ?_
  decide +kernel

theorem step98637 : Forces 17 181 16 [1,3,8,0,10,0,6,14,13,0,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step98638 : Forces 17 181 16 [1,3,8,15,10,0,6,14,13,0,9,0,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 27 ?_
  decide +kernel

theorem step98639 : Forces 17 181 16 [1,3,8,0,10,15,6,14,13,0,9,0,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430c283166cd5246290314716a30a51488e41872083902),(1282,p 0x42d98c60a5282108)] ?_
  decide +kernel

theorem step124128 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,15,9,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step124129 : Forces 17 181 17 [1,3,8,16,10,0,6,14,13,15,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step124130 : Forces 17 181 17 [1,3,8,0,10,16,6,14,13,15,9,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430c28316358a1ac48c62088e41872083902),(555,p 0x85b64c62c2108),(1667,p 0x3a6b5a)] ?_
  decide +kernel

theorem step152535 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,15,9,16,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152536 : Forces 17 181 18 [1,3,8,17,10,0,6,14,13,15,9,16,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152537 : Forces 17 181 18 [1,3,8,0,10,17,6,14,13,15,9,16,0,0,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step152538 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,15,9,16,17,0,5,2] [] Required := by
  refine collision 6 9 11 13 33 ?_
  decide +kernel

theorem step152539 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,15,9,16,0,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124131 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,15,9,16,0,0,5,2] [] Required := by
  refine splitGap ?_ step152535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152536⟩, True.intro⟩, step152537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152538⟩, step152539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124132 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,15,9,0,16,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x42839a6cd62c631444831458a41852082902),(2,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step124133 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,15,9,0,0,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x216cd62c631444831458a41852082902),(2,p 0x6cc630318c)] ?_
  decide +kernel

theorem step98640 : Forces 17 181 16 [1,3,8,0,10,0,6,14,13,15,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step124128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124129⟩, True.intro⟩, step124130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124131⟩, step124132⟩, step124133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124134 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124135 : Forces 17 181 17 [1,3,8,16,10,0,6,14,13,0,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124136 : Forces 17 181 17 [1,3,8,0,10,16,6,14,13,0,9,15,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10c2835841ab366292314816a38a51888e41872083902),(2353,p 0x74d6b45294)] ?_
  decide +kernel

theorem step152540 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,16,9,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152541 : Forces 17 181 18 [1,3,8,17,10,0,6,14,13,16,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152542 : Forces 17 181 18 [1,3,8,0,10,17,6,14,13,16,9,15,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step152543 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,16,9,15,17,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x10a0e690730839654931488e41872083902),(85,p 0x42839a44731458a41852082902)] ?_
  decide +kernel

theorem step152544 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,16,9,15,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124137 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,16,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step152540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152541⟩, True.intro⟩, step152542⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152543⟩, step152544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152545 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152546 : Forces 17 181 18 [1,3,8,17,10,0,6,14,13,0,9,15,16,0,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step152547 : Forces 17 181 18 [1,3,8,0,10,17,6,14,13,0,9,15,16,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step152548 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,17,9,15,16,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x10a0e690730839654931488e41872083902),(85,p 0x42839a44731458a41852082902)] ?_
  decide +kernel

theorem step152549 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,15,16,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124138 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152546⟩, True.intro⟩, step152547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152548⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152550 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,15,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x10a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x10a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x426b5864b524529044731458841842082102),(4,p 0x35ad2e52923c63142108),(2,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step152551 : Forces 17 181 18 [1,3,8,17,10,0,6,14,13,0,9,15,0,16,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step152552 : Forces 17 181 18 [1,3,8,0,10,17,6,14,13,0,9,15,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step171075 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,17,9,15,0,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171076 : Forces 17 181 19 [1,3,8,18,10,0,6,14,13,17,9,15,0,16,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step171077 : Forces 17 181 19 [1,3,8,0,10,18,6,14,13,17,9,15,0,16,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step171078 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,17,9,15,18,16,5,2] [] Required := by
  refine collision 9 12 12 16 41 ?_
  decide +kernel

theorem step152553 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,17,9,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step171075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171076⟩, True.intro⟩, step171077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152554 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,15,17,16,5,2] [] Required := by
  refine collision 6 9 12 14 33 ?_
  decide +kernel

theorem step124139 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,15,0,16,5,2] [] Required := by
  refine splitGap ?_ step152550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152551⟩, True.intro⟩, step152552⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152553⟩, True.intro⟩, True.intro⟩, step152554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98641 : Forces 17 181 16 [1,3,8,0,10,0,6,14,13,0,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124135⟩, True.intro⟩, step124136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124137⟩, True.intro⟩, True.intro⟩, step124138⟩, step124139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124140 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step124141 : Forces 17 181 17 [1,3,8,16,10,0,6,14,13,0,9,0,15,0,5,2] [] Required := by
  refine collision 1 4 7 9 27 ?_
  decide +kernel

theorem step124142 : Forces 17 181 17 [1,3,8,0,10,16,6,14,13,0,9,0,15,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0e6a1418b3662922d4816a38a51888e41872083902),(2353,p 0x1ce70c6305294),(588,p 0xe7385294)] ?_
  decide +kernel

theorem step124143 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,16,9,0,15,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step152555 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152556 : Forces 17 181 18 [1,3,8,17,10,0,6,14,13,0,9,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152557 : Forces 17 181 18 [1,3,8,0,10,17,6,14,13,0,9,16,15,0,5,2] [] Required := by
  refine collision 4 6 7 9 27 ?_
  decide +kernel

theorem step171079 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,17,9,16,15,0,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0e690730839654931478c41862083102),(4,p 0x10a0e690730839654831478c41862083102),(12,p 0x10a0e69073073964c831478c41852082902),(8,p 0x42839a44731458841842082102),(4,p 0x839c3c63142108),(2,p 0x20e7063182108)] ?_
  decide +kernel

theorem step171080 : Forces 17 181 19 [1,3,8,18,10,0,6,14,13,17,9,16,15,0,5,2] [] Required := by
  refine collision 0 5 10 13 40 ?_
  decide +kernel

theorem step171081 : Forces 17 181 19 [1,3,8,0,10,18,6,14,13,17,9,16,15,0,5,2] [] Required := by
  refine priced 10001 [(370,p 0x42839a41cc20e58e72878e41872083902),(371,p 0x2141cd20e60e72c78c41852082902)] ?_
  decide +kernel

theorem step171082 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,17,9,16,15,18,5,2] [] Required := by
  refine collision 10 12 13 16 25 ?_
  decide +kernel

theorem step152558 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,17,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step171079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171080⟩, True.intro⟩, step171081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171083 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,0,9,16,15,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a48c5205a8e54931478c41862083102),(4,p 0xd98a48b5205a8e54831478c41862083102),(12,p 0xd98a48b520528e4c831478c41852082902),(8,p 0x64b524529044731458841842082102),(4,p 0x2e52923c63142108),(2,p 0x14a5063182108)] ?_
  decide +kernel

theorem step171084 : Forces 17 181 19 [1,3,8,18,10,0,6,14,13,0,9,16,15,17,5,2] [] Required := by
  refine collision 1 5 12 16 39 ?_
  decide +kernel

theorem step171085 : Forces 17 181 19 [1,3,8,0,10,18,6,14,13,0,9,16,15,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step171086 : Forces 17 181 19 [1,3,8,0,10,0,6,14,13,18,9,16,15,17,5,2] [] Required := by
  refine collision 8 10 11 13 31 ?_
  decide +kernel

theorem step152559 : Forces 17 181 18 [1,3,8,0,10,0,6,14,13,0,9,16,15,17,5,2] [] Required := by
  refine splitGap ?_ step171083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171084⟩, True.intro⟩, step171085⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171086⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124144 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152556⟩, True.intro⟩, step152557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152558⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124145 : Forces 17 181 17 [1,3,8,0,10,0,6,14,13,0,9,0,15,16,5,2] [] Required := by
  refine priced 8 [(1,p 0x3a6b1664b524529044831458a41852082902),(2,p 0x18c60a528318c)] ?_
  decide +kernel

theorem step98642 : Forces 17 181 16 [1,3,8,0,10,0,6,14,13,0,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124141⟩, True.intro⟩, step124142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124143⟩, True.intro⟩, step124144⟩, True.intro⟩, step124145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98643 : Forces 17 181 16 [1,3,8,0,10,0,6,14,13,0,9,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step78818 : Forces 17 181 15 [1,3,8,0,10,0,6,14,13,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98638⟩, True.intro⟩, step98639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98640⟩, True.intro⟩, step98641⟩, step98642⟩, step98643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98644 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,14,9,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98645 : Forces 17 181 16 [1,3,8,15,10,0,6,0,13,14,9,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step98646 : Forces 17 181 16 [1,3,8,0,10,15,6,0,13,14,9,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430c28316358a1ac4972d0714830a41478e41872083902),(2,p 0x1d6cc6304210)] ?_
  decide +kernel

theorem step124146 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,14,9,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x21861418b1ac50c624631054931478c41862083102),(4,p 0x10c30a0c58d628631254831478c41862083102),(12,p 0x10c309cc58d62863124c831478c41852082902),(8,p 0x8616cc62c631444731458841842082102),(4,p 0x42db263163c63142108),(2,p 0x42d98c6063182108)] ?_
  decide +kernel

theorem step124147 : Forces 17 181 17 [1,3,8,16,10,0,6,15,13,14,9,0,0,0,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step124148 : Forces 17 181 17 [1,3,8,0,10,16,6,15,13,14,9,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430c28316358a1ac48c62088e41872083902),(555,p 0x85b64c62c2108),(1667,p 0x3a6b5a)] ?_
  decide +kernel

theorem step152560 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,14,9,16,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152561 : Forces 17 181 18 [1,3,8,17,10,0,6,15,13,14,9,16,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152562 : Forces 17 181 18 [1,3,8,0,10,17,6,15,13,14,9,16,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step152563 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,14,9,16,17,0,5,2] [] Required := by
  refine collision 7 10 10 13 42 ?_
  decide +kernel

theorem step171087 : Forces 17 181 19 [1,3,8,0,10,0,6,15,13,14,9,16,0,17,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171088 : Forces 17 181 19 [1,3,8,18,10,0,6,15,13,14,9,16,0,17,5,2] [] Required := by
  refine collision 1 5 9 12 39 ?_
  decide +kernel

theorem step171089 : Forces 17 181 19 [1,3,8,0,10,18,6,15,13,14,9,16,0,17,5,2] [] Required := by
  refine collision 5 7 13 16 24 ?_
  decide +kernel

theorem step171090 : Forces 17 181 19 [1,3,8,0,10,0,6,15,13,14,9,16,18,17,5,2] [] Required := by
  refine collision 7 10 12 16 42 ?_
  decide +kernel

theorem step152564 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,14,9,16,0,17,5,2] [] Required := by
  refine splitGap ?_ step171087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171088⟩, True.intro⟩, step171089⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171090⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124149 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,14,9,16,0,0,5,2] [] Required := by
  refine splitGap ?_ step152560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152561⟩, True.intro⟩, step152562⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152563⟩, step152564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124150 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,14,9,0,16,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step124151 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,14,9,0,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98647 : Forces 17 181 16 [1,3,8,0,10,0,6,15,13,14,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step124146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124147⟩, True.intro⟩, step124148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124149⟩, step124150⟩, step124151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124152 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124153 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,14,9,15,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124154 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,14,9,15,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step152565 : Forces 17 181 18 [1,3,8,0,10,0,6,16,13,14,9,15,0,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0d6106ac6b5454931478c41862083102),(4,p 0x430a0d6106ac6b5454831478c41862083102),(12,p 0x430a0d60e6ac6b544c831478c41852082902),(8,p 0x10c26b5844731458841842082102),(4,p 0x426b5a3c63142108),(2,p 0x109ad6863182108)] ?_
  decide +kernel

theorem step152566 : Forces 17 181 18 [1,3,8,17,10,0,6,16,13,14,9,15,0,0,5,2] [] Required := by
  refine collision 1 5 9 12 38 ?_
  decide +kernel

theorem step152567 : Forces 17 181 18 [1,3,8,0,10,17,6,16,13,14,9,15,0,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step152568 : Forces 17 181 18 [1,3,8,0,10,0,6,16,13,14,9,15,17,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x2141cd20e61072c739454931488e41872083902),(85,p 0x42839a44731458a41852082902)] ?_
  decide +kernel

theorem step152569 : Forces 17 181 18 [1,3,8,0,10,0,6,16,13,14,9,15,0,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step124155 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,14,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step152565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152566⟩, True.intro⟩, step152567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152568⟩, step152569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124156 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,15,16,0,5,2] [] Required := by
  refine priced 10002 [(536,p 0x10a0e690730839639ca325a0e54931478e41872083902),(178,p 0x2141cd2a4a0e44731458a41852082902),(1429,p 0xe7384210)] ?_
  decide +kernel

theorem step124157 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,15,0,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98648 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,14,9,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step124152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124153⟩, True.intro⟩, step124154⟩, True.intro⟩, step124155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124156⟩, step124157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124158 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124159 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,14,9,0,15,0,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step124160 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,14,9,0,15,0,5,2] [] Required := by
  refine priced 10006 [(541,p 0x2141cd428316358a1ac4992d0714830941478e41872083902),(270,p 0x850734d98c58c628a92838841858841842082102),(811,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step124161 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,14,9,0,15,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step152570 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,14,9,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152571 : Forces 17 181 18 [1,3,8,17,10,0,6,0,13,14,9,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152572 : Forces 17 181 18 [1,3,8,0,10,17,6,0,13,14,9,16,15,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step152573 : Forces 17 181 18 [1,3,8,0,10,0,6,17,13,14,9,16,15,0,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step152574 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,14,9,16,15,17,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step124162 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152571⟩, True.intro⟩, step152572⟩, True.intro⟩, step152573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124163 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,0,15,16,5,2] [] Required := by
  refine collision 9 11 13 16 23 ?_
  decide +kernel

theorem step98649 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,14,9,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124159⟩, True.intro⟩, step124160⟩, True.intro⟩, step124161⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124162⟩, True.intro⟩, step124163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124164 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step124165 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,14,9,0,0,15,5,2] [] Required := by
  refine collision 1 4 8 10 27 ?_
  decide +kernel

theorem step124166 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,14,9,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124167 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,14,9,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152575 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,14,9,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152576 : Forces 17 181 18 [1,3,8,17,10,0,6,0,13,14,9,16,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152577 : Forces 17 181 18 [1,3,8,0,10,17,6,0,13,14,9,16,0,15,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step152578 : Forces 17 181 18 [1,3,8,0,10,0,6,17,13,14,9,16,0,15,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step152579 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,14,9,16,17,15,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step124168 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step152575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152576⟩, True.intro⟩, step152577⟩, True.intro⟩, step152578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124169 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,14,9,0,16,15,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step98650 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,14,9,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step124164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124165⟩, True.intro⟩, step124166⟩, True.intro⟩, step124167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124168⟩, step124169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78819 : Forces 17 181 15 [1,3,8,0,10,0,6,0,13,14,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98645⟩, True.intro⟩, step98646⟩, True.intro⟩, step98647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98648⟩, step98649⟩, step98650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98651 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98652 : Forces 17 181 16 [1,3,8,15,10,0,6,0,13,0,9,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 23 ?_
  decide +kernel

theorem step98653 : Forces 17 181 16 [1,3,8,0,10,15,6,0,13,0,9,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step124170 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124171 : Forces 17 181 17 [1,3,8,16,10,0,6,15,13,0,9,14,0,0,5,2] [] Required := by
  refine collision 0 4 7 9 28 ?_
  decide +kernel

theorem step124172 : Forces 17 181 17 [1,3,8,0,10,16,6,15,13,0,9,14,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10c2835841ab366292314816a38a51888e41872083902),(2353,p 0x74d6b45294)] ?_
  decide +kernel

theorem step124173 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,16,9,14,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124174 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,14,16,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41872083902),(413,p 0x2141cd20e61072cd98a48b5205a8e4c931478c41862083102),(83,p 0x850734739864b524529044731458a41852082902),(1487,p 0xe7385294)] ?_
  decide +kernel

theorem step124175 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,14,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98654 : Forces 17 181 16 [1,3,8,0,10,0,6,15,13,0,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124171⟩, True.intro⟩, step124172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124173⟩, True.intro⟩, True.intro⟩, step124174⟩, step124175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124176 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,15,9,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124177 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,15,9,14,0,0,5,2] [] Required := by
  refine collision 0 5 9 12 38 ?_
  decide +kernel

theorem step124178 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,15,9,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835639aa1ad499310714830941478e41872083902),(1,p 0x74d6b44210)] ?_
  decide +kernel

theorem step124179 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,15,9,14,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124180 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,15,9,14,16,0,5,2] [] Required := by
  refine priced 10002 [(536,p 0x10a0e690730839639ca325a0e54931478e41872083902),(178,p 0x2141cd2a4a0e44731458a41852082902),(1429,p 0xe7384210)] ?_
  decide +kernel

theorem step124181 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,15,9,14,0,16,5,2] [] Required := by
  refine collision 10 12 13 16 23 ?_
  decide +kernel

theorem step98655 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,15,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124177⟩, True.intro⟩, step124178⟩, True.intro⟩, step124179⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124180⟩, step124181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98656 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,14,15,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x42839a41cc20e59d3549325a0e54931478e41872083902),(397,p 0x42839a41cc20e59b31492e5a0e4c931478e41862083102),(79,p 0x2141cd1ce6192d492a4a0e44731458a41852082902),(1429,p 0x1ce70a5284210),(159,p 0xe7385294)] ?_
  decide +kernel

theorem step124182 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,0,9,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124183 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,0,9,14,0,15,5,2] [] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x10a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x42835839ab3662925ca41c99062873103186),(8,p 0x84d6b0c96a495250722398a),(4,p 0xd6b4b94a49121071e318a),(2,p 0x35ad14a508420318c)] ?_
  decide +kernel

theorem step124184 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,0,9,14,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124185 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,0,9,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152580 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,16,9,14,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152581 : Forces 17 181 18 [1,3,8,17,10,0,6,0,13,16,9,14,0,15,5,2] [] Required := by
  refine collision 0 5 9 12 39 ?_
  decide +kernel

theorem step152582 : Forces 17 181 18 [1,3,8,0,10,17,6,0,13,16,9,14,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step152583 : Forces 17 181 18 [1,3,8,0,10,0,6,17,13,16,9,14,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step152584 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,16,9,14,17,15,5,2] [] Required := by
  refine collision 9 12 12 16 39 ?_
  decide +kernel

theorem step124186 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,16,9,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step152580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152581⟩, True.intro⟩, step152582⟩, True.intro⟩, step152583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124187 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,0,9,14,16,15,5,2] [] Required := by
  refine priced 9998 [(333,p 0x1b31492e5a0e4c931478e41862083102),(667,p 0x192d492a4a0e44731458a41852082902),(2000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step98657 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step124182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124183⟩, True.intro⟩, step124184⟩, True.intro⟩, step124185⟩, True.intro⟩, step124186⟩, True.intro⟩, True.intro⟩, step124187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78820 : Forces 17 181 15 [1,3,8,0,10,0,6,0,13,0,9,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step98651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98652⟩, True.intro⟩, step98653⟩, True.intro⟩, step98654⟩, True.intro⟩, step98655⟩, True.intro⟩, True.intro⟩, step98656⟩, step98657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98658 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step98659 : Forces 17 181 16 [1,3,8,15,10,0,6,0,13,0,9,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step98660 : Forces 17 181 16 [1,3,8,0,10,15,6,0,13,0,9,0,14,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step124188 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step124189 : Forces 17 181 17 [1,3,8,16,10,0,6,15,13,0,9,0,14,0,5,2] [] Required := by
  refine collision 0 4 7 9 28 ?_
  decide +kernel

theorem step124190 : Forces 17 181 17 [1,3,8,0,10,16,6,15,13,0,9,0,14,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0e6a1418b3662922d4816a38a51888e41872083902),(2353,p 0x1ce70c6305294),(588,p 0xe7385294)] ?_
  decide +kernel

theorem step124191 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,16,9,0,14,0,5,2] [] Required := by
  refine priced 10002 [(154,p 0x10a0e6a1418b1ac50d624631054931488e41872083902),(923,p 0x42839a6cd62c631444731458a41852082902),(2615,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step152585 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,0,9,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152586 : Forces 17 181 18 [1,3,8,17,10,0,6,15,13,0,9,16,14,0,5,2] [] Required := by
  refine collision 0 5 10 13 39 ?_
  decide +kernel

theorem step152587 : Forces 17 181 18 [1,3,8,0,10,17,6,15,13,0,9,16,14,0,5,2] [] Required := by
  refine priced 10004 [(222,p 0x850734839841cb366a92314816a38a51888e41872083902),(445,p 0x42839a41cc20e59b314916a40b51c78e41862083102),(2000,p 0xe7385294)] ?_
  decide +kernel

theorem step152588 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,17,9,16,14,0,5,2] [] Required := by
  refine collision 8 10 11 13 30 ?_
  decide +kernel

theorem step152589 : Forces 17 181 18 [1,3,8,0,10,0,6,15,13,0,9,16,14,17,5,2] [] Required := by
  refine priced 10002 [(263,p 0xd98a48b5205a8e4c931478e41862083102),(790,p 0x64b524529044731458a41852082902),(2368,p 0xa528318c)] ?_
  decide +kernel

theorem step124192 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step152585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152586⟩, True.intro⟩, step152587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124193 : Forces 17 181 17 [1,3,8,0,10,0,6,15,13,0,9,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98661 : Forces 17 181 16 [1,3,8,0,10,0,6,15,13,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step124188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124189⟩, True.intro⟩, step124190⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124191⟩, True.intro⟩, step124192⟩, True.intro⟩, step124193⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98662 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,15,9,0,14,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x42839a85062c73143589325a0e54931478e41872083902),(1,p 0x2141cd3a6b16318a2a4a0e44731458a41852082902),(2,p 0x2141cd366b16318a2a4a0e44731458a41852082902),(8,p 0x39ce18c608420318c)] ?_
  decide +kernel

theorem step98663 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,15,14,0,5,2] [] Required := by
  refine priced 9999 [(238,p 0x42839a41cc20e59d3549325a0e54931478e41872083902),(397,p 0x42839a41cc20e59b31492e5a0e4c931478e41862083102),(79,p 0x2141cd1ce6192d492a4a0e44731458a41852082902),(1429,p 0x1ce70a5284210),(159,p 0xe7385294)] ?_
  decide +kernel

theorem step98664 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,0,14,15,5,2] [] Required := by
  refine priced 10000 [(208,p 0x10a0c59b31492e5a0e54931478e41872083902),(834,p 0xe9ac5992d492a4a0e44731458a41852082902),(2291,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step78821 : Forces 17 181 15 [1,3,8,0,10,0,6,0,13,0,9,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step98658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98659⟩, True.intro⟩, step98660⟩, True.intro⟩, step98661⟩, True.intro⟩, step98662⟩, True.intro⟩, step98663⟩, True.intro⟩, step98664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98665 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step98666 : Forces 17 181 16 [1,3,8,15,10,0,6,0,13,0,9,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step98667 : Forces 17 181 16 [1,3,8,0,10,15,6,0,13,0,9,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step98668 : Forces 17 181 16 [1,3,8,0,10,0,6,15,13,0,9,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step98669 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,15,9,0,0,14,5,2] [] Required := by
  refine priced 10000 [(208,p 0x2185062c6b1431892e5a0e54931478e41872083902),(834,p 0x10b66b16318a2a4a0e44731458a41852082902),(2291,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step124194 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,0,9,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124195 : Forces 17 181 17 [1,3,8,16,10,0,6,0,13,0,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step124196 : Forces 17 181 17 [1,3,8,0,10,16,6,0,13,0,9,15,0,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106acd98a4972d0714830941478e41872083902),(3,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step124197 : Forces 17 181 17 [1,3,8,0,10,0,6,16,13,0,9,15,0,14,5,2] [] Required := by
  refine priced 9 [(1,p 0x84d6b06b5664b524529044731458a41852082902),(1,p 0x35ad14a5073182108),(2,p 0x1ad68a528318c)] ?_
  decide +kernel

theorem step152590 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,16,9,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152591 : Forces 17 181 18 [1,3,8,17,10,0,6,0,13,16,9,15,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152592 : Forces 17 181 18 [1,3,8,0,10,17,6,0,13,16,9,15,0,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab1ad5172d0714830941478e41872083902),(3,p 0xd6b44210)] ?_
  decide +kernel

theorem step152593 : Forces 17 181 18 [1,3,8,0,10,0,6,17,13,16,9,15,0,14,5,2] [] Required := by
  refine priced 10 [(1,p 0x84e6b06b5644731458a41852082902),(2,p 0x1ad6873182108),(1,p 0xd6b4318c)] ?_
  decide +kernel

theorem step152594 : Forces 17 181 18 [1,3,8,0,10,0,6,0,13,16,9,15,17,14,5,2] [] Required := by
  refine collision 8 11 12 16 38 ?_
  decide +kernel

theorem step124198 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,16,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step152590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152591⟩, True.intro⟩, step152592⟩, True.intro⟩, step152593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124199 : Forces 17 181 17 [1,3,8,0,10,0,6,0,13,0,9,15,16,14,5,2] [] Required := by
  refine priced 9998 [(333,p 0x1b31492e5a0e4c931478e41862083102),(667,p 0x192d492a4a0e44731458a41852082902),(2000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step98670 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step124194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124195⟩, True.intro⟩, step124196⟩, True.intro⟩, step124197⟩, True.intro⟩, step124198⟩, True.intro⟩, True.intro⟩, step124199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98671 : Forces 17 181 16 [1,3,8,0,10,0,6,0,13,0,9,0,15,14,5,2] [] Required := by
  refine priced 10000 [(208,p 0x10a0c59b31492e5a0e54931478e41872083902),(834,p 0xe9ac5992d492a4a0e44731458a41852082902),(2291,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step78822 : Forces 17 181 15 [1,3,8,0,10,0,6,0,13,0,9,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step98665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98666⟩, True.intro⟩, step98667⟩, True.intro⟩, step98668⟩, True.intro⟩, step98669⟩, True.intro⟩, step98670⟩, step98671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61924 : Forces 17 181 14 [1,3,8,0,10,0,6,0,13,0,9,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78816⟩, True.intro⟩, step78817⟩, True.intro⟩, step78818⟩, True.intro⟩, step78819⟩, True.intro⟩, step78820⟩, step78821⟩, step78822⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure17L181

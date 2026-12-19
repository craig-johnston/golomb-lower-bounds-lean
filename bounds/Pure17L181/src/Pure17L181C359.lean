import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step78615 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step78616 : Forces 17 181 15 [1,3,8,14,13,0,6,0,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step78617 : Forces 17 181 15 [1,3,8,0,13,14,6,0,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 10006 [(541,p 0x86185062cd9aa4992d0714830941478e41872083902),(135,p 0x430b6631664b524a92838841858841842082102),(135,p 0x430b663165cb524992838841858841842082102),(946,p 0x3ed98c60a5284210)] ?_
  decide +kernel

theorem step98203 : Forces 17 181 16 [1,3,8,0,13,0,6,14,9,0,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step98204 : Forces 17 181 16 [1,3,8,15,13,0,6,14,9,0,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step98205 : Forces 17 181 16 [1,3,8,0,13,15,6,14,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430c283166cd5246290314716a30a51488e41872083902),(1282,p 0x42d98c60a5282108)] ?_
  decide +kernel

theorem step98206 : Forces 17 181 16 [1,3,8,0,13,0,6,14,9,15,10,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2e9ac58c62863124c831468a41852082902),(1,p 0x1d6cc630318c),(1,p 0xeb66318)] ?_
  decide +kernel

theorem step123558 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step123559 : Forces 17 181 17 [1,3,8,16,13,0,6,14,9,0,10,15,0,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step123560 : Forces 17 181 17 [1,3,8,0,13,16,6,14,9,0,10,15,0,0,5,2] [] Required := by
  refine collision 4 6 6 9 29 ?_
  decide +kernel

theorem step123561 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,16,10,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step123562 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,15,16,0,5,2] [] Required := by
  refine priced 10004 [(164,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41872083902),(820,p 0x10a0e690730c98a48b520528e4c831468a41852082902),(327,p 0x1ce70a528318c),(328,p 0xe738318c)] ?_
  decide +kernel

theorem step123563 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,15,0,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step98207 : Forces 17 181 16 [1,3,8,0,13,0,6,14,9,0,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step123558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123559⟩, True.intro⟩, step123560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123561⟩, True.intro⟩, True.intro⟩, step123562⟩, step123563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123564 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step123565 : Forces 17 181 17 [1,3,8,16,13,0,6,14,9,0,10,0,15,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step123566 : Forces 17 181 17 [1,3,8,0,13,16,6,14,9,0,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 6 9 29 ?_
  decide +kernel

theorem step123567 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,16,10,0,15,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x850734e9ac58c62863124c831458a41852082902),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step152155 : Forces 17 181 18 [1,3,8,0,13,0,6,14,9,0,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152156 : Forces 17 181 18 [1,3,8,17,13,0,6,14,9,0,10,16,15,0,5,2] [] Required := by
  refine collision 1 5 10 13 41 ?_
  decide +kernel

theorem step152157 : Forces 17 181 18 [1,3,8,0,13,17,6,14,9,0,10,16,15,0,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step152158 : Forces 17 181 18 [1,3,8,0,13,0,6,14,9,17,10,16,15,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step152159 : Forces 17 181 18 [1,3,8,0,13,0,6,14,9,0,10,16,15,17,5,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831468a41852082902)] ?_
  decide +kernel

theorem step123568 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152156⟩, True.intro⟩, step152157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123569 : Forces 17 181 17 [1,3,8,0,13,0,6,14,9,0,10,0,15,16,5,2] [] Required := by
  refine collision 7 9 13 16 23 ?_
  decide +kernel

theorem step98208 : Forces 17 181 16 [1,3,8,0,13,0,6,14,9,0,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step123564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123565⟩, True.intro⟩, step123566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123567⟩, True.intro⟩, step123568⟩, True.intro⟩, step123569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98209 : Forces 17 181 16 [1,3,8,0,13,0,6,14,9,0,10,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step78618 : Forces 17 181 15 [1,3,8,0,13,0,6,14,9,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98204⟩, True.intro⟩, step98205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98206⟩, True.intro⟩, step98207⟩, step98208⟩, step98209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98210 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,14,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step98211 : Forces 17 181 16 [1,3,8,15,13,0,6,0,9,14,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step123570 : Forces 17 181 17 [1,3,8,0,13,15,6,0,9,14,10,0,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430c28316358a18c4992d0714830941478c41862083102),(4,p 0x430c28316358a18c4972d0714830841478c41862083102),(12,p 0x430c27316358a18c497290712830841478c41852082902),(8,p 0x10c2d98c58c628a92838841858841842082102),(4,p 0x42db2631644841c2108),(2,p 0x42d98c6084202108)] ?_
  decide +kernel

theorem step123571 : Forces 17 181 17 [1,3,8,16,13,15,6,0,9,14,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step123572 : Forces 17 181 17 [1,3,8,0,13,15,6,16,9,14,10,0,0,0,5,2] [] Required := by
  refine priced 10000 [(769,p 0x21861398b1ac50c62478c41852082902),(257,p 0x10c2d98c58c62858841842082102),(256,p 0x85b64c62c2108)] ?_
  decide +kernel

theorem step123573 : Forces 17 181 17 [1,3,8,0,13,15,6,0,9,14,10,16,0,0,5,2] [] Required := by
  refine priced 49 [(1,p 0x218506b0835639aa1ad499310716830a41488e41872083902),(1,p 0x218506b0835639aa1ad499310716830a41478e41872083902),(1,p 0x218506b0835635aa1ad4992d0714830941478e41872083902)] ?_
  decide +kernel

theorem step123574 : Forces 17 181 17 [1,3,8,0,13,15,6,0,9,14,10,0,16,0,5,2] [] Required := by
  refine priced 10006 [(541,p 0x2141cd428316358a1ac4992d0714830941478e41872083902),(270,p 0x850734d98c58c628a92838841858841842082102),(811,p 0x1ce70c6304210)] ?_
  decide +kernel

theorem step123575 : Forces 17 181 17 [1,3,8,0,13,15,6,0,9,14,10,0,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98212 : Forces 17 181 16 [1,3,8,0,13,15,6,0,9,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step123570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123573⟩, step123574⟩, step123575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98213 : Forces 17 181 16 [1,3,8,0,13,0,6,15,9,14,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step123576 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,15,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step123577 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,14,10,15,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step123578 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,14,10,15,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x218506b0835635aa1ad4992d0714830941478e41872083902),(2,p 0x74d6b44210)] ?_
  decide +kernel

theorem step123579 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,14,10,15,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step152160 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,15,16,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152161 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,14,10,15,16,0,5,2] [] Required := by
  refine collision 1 5 10 13 41 ?_
  decide +kernel

theorem step152162 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,14,10,15,16,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152163 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,14,10,15,16,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step152164 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,15,16,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step123580 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,15,16,0,5,2] [] Required := by
  refine splitGap ?_ step152160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152161⟩, True.intro⟩, step152162⟩, True.intro⟩, step152163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123581 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,15,0,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98214 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,14,10,15,0,0,5,2] [] Required := by
  refine splitGap ?_ step123576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123577⟩, True.intro⟩, step123578⟩, True.intro⟩, step123579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123580⟩, step123581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123582 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step123583 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,14,10,0,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step152165 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,14,10,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152166 : Forces 17 181 18 [1,3,8,17,13,16,6,0,9,14,10,0,15,0,5,2] [] Required := by
  refine collision 0 4 4 6 29 ?_
  decide +kernel

theorem step152167 : Forces 17 181 18 [1,3,8,0,13,16,6,17,9,14,10,0,15,0,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step152168 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,14,10,17,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc20e5992d0714830941478e41872083902),(2,p 0xe7384210)] ?_
  decide +kernel

theorem step152169 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,14,10,0,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step123584 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step152165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152168⟩, True.intro⟩, step152169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123585 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,14,10,0,15,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x850734e9ac58c62863124c831458a41852082902),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step152170 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152171 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,14,10,16,15,0,5,2] [] Required := by
  refine collision 1 5 10 13 41 ?_
  decide +kernel

theorem step152172 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,14,10,16,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152173 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,14,10,16,15,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152174 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,16,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step123586 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152171⟩, True.intro⟩, step152172⟩, True.intro⟩, step152173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123587 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,0,15,16,5,2] [] Required := by
  refine collision 8 10 13 16 23 ?_
  decide +kernel

theorem step98215 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step123582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123583⟩, True.intro⟩, step123584⟩, True.intro⟩, step123585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123586⟩, True.intro⟩, step123587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123588 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step123589 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,14,10,0,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step123590 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,14,10,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123591 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,14,10,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152175 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152176 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,14,10,16,0,15,5,2] [] Required := by
  refine priced 10004 [(233,p 0x8506b0835639aa1ad49931072a498a1cc40e61873083982),(25,p 0x8506b0835639aa1ad4992d072a498a1cc40e61873083982),(56,p 0x8506b0835639aa1ad4972d072a498a1cc40e61873083982),(26,p 0x42835841ab1cd5172d072a498a1cc40e61873083982),(213,p 0x2141ac1ad595290726418a),(227,p 0x2139ac1ad595250722398a),(88,p 0x2135ac1ad595250722398a),(126,p 0x109ad615250722398a),(264,p 0x6b5a44841c398c)] ?_
  decide +kernel

theorem step152177 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,14,10,16,0,15,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152178 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,14,10,16,0,15,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152179 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,14,10,16,17,15,5,2] [] Required := by
  refine collision 8 11 11 13 33 ?_
  decide +kernel

theorem step123592 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step152175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152176⟩, True.intro⟩, step152177⟩, True.intro⟩, step152178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123593 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,14,10,0,16,15,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b16318a2a4a0e44731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step98216 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,14,10,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step123588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123589⟩, True.intro⟩, step123590⟩, True.intro⟩, step123591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123592⟩, step123593⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78619 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step98210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98211⟩, True.intro⟩, step98212⟩, True.intro⟩, step98213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98214⟩, step98215⟩, step98216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98217 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step98218 : Forces 17 181 16 [1,3,8,15,13,0,6,0,9,0,10,14,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a4992d072a498a1cc40c61863083182),(4,p 0x430a0d6106acd98a4972d072a418a1cc40c61863083182),(12,p 0x10c2835839ab3662925ca41c99062873103186),(8,p 0x2184d6b0c96a495250722398a),(4,p 0x84d6b4b94a49121071e318a),(2,p 0x2135ad14a508420318c)] ?_
  decide +kernel

theorem step98219 : Forces 17 181 16 [1,3,8,0,13,15,6,0,9,0,10,14,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0d6106ace9aa4992d0714830941488e41872083902),(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(4,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step98220 : Forces 17 181 16 [1,3,8,0,13,0,6,15,9,0,10,14,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step98221 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,15,10,14,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step123594 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,14,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b3149325a0e54931478c41862083102),(4,p 0x42839a41cc20e59b31492e5a0e54831478c41862083102),(12,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(8,p 0x10a0e6992d492a4a0e44731458841842082102),(4,p 0x20e717294922420e3c63142108),(2,p 0x839c294a1084063182108)] ?_
  decide +kernel

theorem step123595 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,0,10,14,15,0,5,2] [] Required := by
  refine collision 3 5 11 13 29 ?_
  decide +kernel

theorem step123596 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,0,10,14,15,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step152180 : Forces 17 181 18 [1,3,8,0,13,0,6,16,9,0,10,14,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd20e61072cd98a48c5205a8e54931478c41862083102),(4,p 0x2141cd20e61072cd98a48b5205a8e54831478c41862083102),(12,p 0x2141cd20e60e72cd98a48b520528e4c831478c41852082902),(8,p 0x42839a64b524529044731458841842082102),(4,p 0x41ce2e52923c63142108),(2,p 0x41ce14a5063182108)] ?_
  decide +kernel

theorem step152181 : Forces 17 181 18 [1,3,8,17,13,0,6,16,9,0,10,14,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152182 : Forces 17 181 18 [1,3,8,0,13,17,6,16,9,0,10,14,15,0,5,2] [] Required := by
  refine collision 5 8 10 13 39 ?_
  decide +kernel

theorem step152183 : Forces 17 181 18 [1,3,8,0,13,0,6,16,9,17,10,14,15,0,5,2] [] Required := by
  refine priced 9994 [(312,p 0x10a0e690730839654931478e41862083102),(625,p 0x10a0e69073073964c831468a41852082902)] ?_
  decide +kernel

theorem step152184 : Forces 17 181 18 [1,3,8,0,13,0,6,16,9,0,10,14,15,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step123597 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,0,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step152180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152181⟩, True.intro⟩, step152182⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152185 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,16,10,14,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152186 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,16,10,14,15,0,5,2] [] Required := by
  refine collision 0 4 11 13 29 ?_
  decide +kernel

theorem step152187 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,16,10,14,15,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc20e5992d0714830941478e41872083902),(2,p 0xe7384210)] ?_
  decide +kernel

theorem step152188 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,16,10,14,15,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step152189 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,16,10,14,15,17,5,2] [] Required := by
  refine collision 10 12 13 16 24 ?_
  decide +kernel

theorem step123598 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,16,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step152185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152186⟩, True.intro⟩, step152187⟩, True.intro⟩, step152188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152190 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,0,10,14,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step152191 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,0,10,14,15,16,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step152192 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,0,10,14,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152193 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,0,10,14,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step152194 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,17,10,14,15,16,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step123599 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,14,15,16,5,2] [] Required := by
  refine splitGap ?_ step152190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152191⟩, True.intro⟩, step152192⟩, True.intro⟩, step152193⟩, True.intro⟩, step152194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98222 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,14,15,0,5,2] [] Required := by
  refine splitGap ?_ step123594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123595⟩, True.intro⟩, step123596⟩, True.intro⟩, step123597⟩, True.intro⟩, step123598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123600 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step123601 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,0,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step123602 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,0,10,14,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step123603 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,0,10,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152195 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,16,10,14,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152196 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,16,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step170971 : Forces 17 181 19 [1,3,8,0,13,17,6,0,9,16,10,14,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step170972 : Forces 17 181 19 [1,3,8,18,13,17,6,0,9,16,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step170973 : Forces 17 181 19 [1,3,8,0,13,17,6,18,9,16,10,14,0,15,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step170974 : Forces 17 181 19 [1,3,8,0,13,17,6,0,9,16,10,14,18,15,5,2] [] Required := by
  refine collision 9 12 12 16 40 ?_
  decide +kernel

theorem step152197 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,16,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step170971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170972⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152198 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,16,10,14,0,15,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step170975 : Forces 17 181 19 [1,3,8,0,13,0,6,0,9,16,10,14,17,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step170976 : Forces 17 181 19 [1,3,8,18,13,0,6,0,9,16,10,14,17,15,5,2] [] Required := by
  refine collision 2 5 12 16 39 ?_
  decide +kernel

theorem step170977 : Forces 17 181 19 [1,3,8,0,13,18,6,0,9,16,10,14,17,15,5,2] [] Required := by
  refine collision 4 7 12 15 37 ?_
  decide +kernel

theorem step170978 : Forces 17 181 19 [1,3,8,0,13,0,6,18,9,16,10,14,17,15,5,2] [] Required := by
  refine collision 7 11 11 16 53 ?_
  decide +kernel

theorem step152199 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,16,10,14,17,15,5,2] [] Required := by
  refine splitGap ?_ step170975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170976⟩, True.intro⟩, step170977⟩, True.intro⟩, step170978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123604 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,16,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step152195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152196⟩, True.intro⟩, step152197⟩, True.intro⟩, step152198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152200 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,0,10,14,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step152201 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,0,10,14,16,15,5,2] [] Required := by
  refine collision 2 5 12 16 38 ?_
  decide +kernel

theorem step152202 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,0,10,14,16,15,5,2] [] Required := by
  refine collision 4 7 12 15 36 ?_
  decide +kernel

theorem step170979 : Forces 17 181 19 [1,3,8,0,13,0,6,17,9,0,10,14,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a48c5205a8e54931478c41862083102),(4,p 0xd98a48b5205a8e54831478c41862083102),(12,p 0xd98a48b520528e4c831478c41852082902),(8,p 0x64b524529044731458841842082102),(4,p 0x2e52923c63142108),(2,p 0x14a5063182108)] ?_
  decide +kernel

theorem step170980 : Forces 17 181 19 [1,3,8,18,13,0,6,17,9,0,10,14,16,15,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step170981 : Forces 17 181 19 [1,3,8,0,13,18,6,17,9,0,10,14,16,15,5,2] [] Required := by
  refine collision 4 6 12 14 31 ?_
  decide +kernel

theorem step170982 : Forces 17 181 19 [1,3,8,0,13,0,6,17,9,18,10,14,16,15,5,2] [] Required := by
  refine collision 6 10 11 15 50 ?_
  decide +kernel

theorem step152203 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,0,10,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step170979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170980⟩, True.intro⟩, step170981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152204 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,17,10,14,16,15,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step123605 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,14,16,15,5,2] [] Required := by
  refine splitGap ?_ step152200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152201⟩, True.intro⟩, step152202⟩, True.intro⟩, step152203⟩, True.intro⟩, step152204⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98223 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step123600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123601⟩, True.intro⟩, step123602⟩, True.intro⟩, step123603⟩, True.intro⟩, step123604⟩, True.intro⟩, True.intro⟩, step123605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78620 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step98217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98218⟩, True.intro⟩, step98219⟩, True.intro⟩, step98220⟩, True.intro⟩, step98221⟩, True.intro⟩, True.intro⟩, step98222⟩, step98223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98224 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step98225 : Forces 17 181 16 [1,3,8,15,13,0,6,0,9,0,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step98226 : Forces 17 181 16 [1,3,8,0,13,15,6,0,9,0,10,0,14,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step123606 : Forces 17 181 17 [1,3,8,0,13,0,6,15,9,0,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step123607 : Forces 17 181 17 [1,3,8,16,13,0,6,15,9,0,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step123608 : Forces 17 181 17 [1,3,8,0,13,16,6,15,9,0,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(417,p 0x10a0e6a1418b366a92314816a38a51878e41862083102),(833,p 0x42839a6cd62cb96a48a52058841842082102)] ?_
  decide +kernel

theorem step123609 : Forces 17 181 17 [1,3,8,0,13,0,6,15,9,16,10,0,14,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x850734e9ac58c62863124c831458a41852082902),(1,p 0x1ce70c630318c)] ?_
  decide +kernel

theorem step123610 : Forces 17 181 17 [1,3,8,0,13,0,6,15,9,0,10,16,14,0,5,2] [] Required := by
  refine collision 6 9 11 13 30 ?_
  decide +kernel

theorem step123611 : Forces 17 181 17 [1,3,8,0,13,0,6,15,9,0,10,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step98227 : Forces 17 181 16 [1,3,8,0,13,0,6,15,9,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step123606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123607⟩, True.intro⟩, step123608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123609⟩, True.intro⟩, step123610⟩, True.intro⟩, step123611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123612 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step123613 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,15,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step152205 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,15,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x2141cd428316358a18c4992d0714830941478c41862083102),(4,p 0x2141cd428316358a18c4972d0714830841478c41862083102),(12,p 0x2141cd427316358a18c497290712830841478c41852082902),(8,p 0x850734d98c58c628a92838841858841842082102),(4,p 0x41ce32631644841c2108),(2,p 0x41ce18c6084202108)] ?_
  decide +kernel

theorem step152206 : Forces 17 181 18 [1,3,8,17,13,16,6,0,9,15,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step152207 : Forces 17 181 18 [1,3,8,0,13,16,6,17,9,15,10,0,14,0,5,2] [] Required := by
  refine priced 10003 [(323,p 0x2141cd428316358a1ac48c62078e41872083902),(967,p 0x850734d9ac58c62858841842082102),(323,p 0xe7386318)] ?_
  decide +kernel

theorem step152208 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,15,10,17,14,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x42839a41cc20e5992d0714830941478e41872083902),(2,p 0xe7384210)] ?_
  decide +kernel

theorem step152209 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,15,10,0,14,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step123614 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step152205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152206⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152207⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152208⟩, True.intro⟩, step152209⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123615 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,15,10,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152210 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,15,10,16,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152211 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,15,10,16,14,0,5,2] [] Required := by
  refine collision 3 5 11 13 30 ?_
  decide +kernel

theorem step152212 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,15,10,16,14,0,5,2] [] Required := by
  refine collision 4 6 11 13 30 ?_
  decide +kernel

theorem step152213 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,15,10,16,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152214 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,15,10,16,14,17,5,2] [] Required := by
  refine collision 8 10 13 16 24 ?_
  decide +kernel

theorem step123616 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,16,14,0,5,2] [] Required := by
  refine splitGap ?_ step152210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152211⟩, True.intro⟩, step152212⟩, True.intro⟩, step152213⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152214⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123617 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,0,14,16,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b16318a2a4a0e44731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step98228 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step123612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123613⟩, True.intro⟩, step123614⟩, True.intro⟩, step123615⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123616⟩, True.intro⟩, step123617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123618 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,15,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a41cc20e59b3149325a0e54931478c41862083102),(4,p 0x42839a41cc20e59b31492e5a0e54831478c41862083102),(12,p 0x42839a41cc1ce59b31492e520e4c831478c41852082902),(8,p 0x10a0e6992d492a4a0e44731458841842082102),(4,p 0x20e717294922420e3c63142108),(2,p 0x839c294a1084063182108)] ?_
  decide +kernel

theorem step123619 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,0,10,15,14,0,5,2] [] Required := by
  refine collision 3 5 11 13 29 ?_
  decide +kernel

theorem step123620 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,0,10,15,14,0,5,2] [] Required := by
  refine collision 4 6 11 13 29 ?_
  decide +kernel

theorem step123621 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,0,10,15,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step123622 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,16,10,15,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step152215 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,0,10,15,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step152216 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,0,10,15,14,16,5,2] [] Required := by
  refine collision 3 5 12 14 30 ?_
  decide +kernel

theorem step152217 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,0,10,15,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152218 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,0,10,15,14,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step170983 : Forces 17 181 19 [1,3,8,0,13,0,6,0,9,17,10,15,14,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step170984 : Forces 17 181 19 [1,3,8,18,13,0,6,0,9,17,10,15,14,16,5,2] [] Required := by
  refine collision 0 4 12 14 30 ?_
  decide +kernel

theorem step170985 : Forces 17 181 19 [1,3,8,0,13,18,6,0,9,17,10,15,14,16,5,2] [] Required := by
  refine collision 4 7 12 16 37 ?_
  decide +kernel

theorem step170986 : Forces 17 181 19 [1,3,8,0,13,0,6,18,9,17,10,15,14,16,5,2] [] Required := by
  refine collision 6 10 11 15 50 ?_
  decide +kernel

theorem step152219 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,17,10,15,14,16,5,2] [] Required := by
  refine splitGap ?_ step170983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170984⟩, True.intro⟩, step170985⟩, True.intro⟩, step170986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123623 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,15,14,16,5,2] [] Required := by
  refine splitGap ?_ step152215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152216⟩, True.intro⟩, step152217⟩, True.intro⟩, step152218⟩, True.intro⟩, step152219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98229 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,15,14,0,5,2] [] Required := by
  refine splitGap ?_ step123618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123619⟩, True.intro⟩, step123620⟩, True.intro⟩, step123621⟩, True.intro⟩, step123622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98230 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,0,14,15,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5992d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step78621 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step98224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98225⟩, True.intro⟩, step98226⟩, True.intro⟩, step98227⟩, True.intro⟩, step98228⟩, True.intro⟩, step98229⟩, True.intro⟩, step98230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98231 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step98232 : Forces 17 181 16 [1,3,8,15,13,0,6,0,9,0,10,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step98233 : Forces 17 181 16 [1,3,8,0,13,15,6,0,9,0,10,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step98234 : Forces 17 181 16 [1,3,8,0,13,0,6,15,9,0,10,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step123624 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step123625 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,15,10,0,0,14,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step123626 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,15,10,0,0,14,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x10b663164c941c58841842082102),(1666,p 0xdb2631644841c2108)] ?_
  decide +kernel

theorem step123627 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,15,10,0,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step152220 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,15,10,16,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152221 : Forces 17 181 18 [1,3,8,17,13,0,6,0,9,15,10,16,0,14,5,2] [] Required := by
  refine collision 1 5 9 12 41 ?_
  decide +kernel

theorem step170987 : Forces 17 181 19 [1,3,8,0,13,17,6,0,9,15,10,16,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step170988 : Forces 17 181 19 [1,3,8,18,13,17,6,0,9,15,10,16,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step170989 : Forces 17 181 19 [1,3,8,0,13,17,6,18,9,15,10,16,0,14,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step170990 : Forces 17 181 19 [1,3,8,0,13,17,6,0,9,15,10,16,18,14,5,2] [] Required := by
  refine collision 8 11 11 13 34 ?_
  decide +kernel

theorem step152222 : Forces 17 181 18 [1,3,8,0,13,17,6,0,9,15,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step170987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152223 : Forces 17 181 18 [1,3,8,0,13,0,6,17,9,15,10,16,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step152224 : Forces 17 181 18 [1,3,8,0,13,0,6,0,9,15,10,16,17,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step123628 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,16,0,14,5,2] [] Required := by
  refine splitGap ?_ step152220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152221⟩, True.intro⟩, step152222⟩, True.intro⟩, step152223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152224⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123629 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,15,10,0,16,14,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x366b16318a2a4a0e44731458a41842082102),(1666,p 0xc630318c)] ?_
  decide +kernel

theorem step98235 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,15,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step123624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123625⟩, True.intro⟩, step123626⟩, True.intro⟩, step123627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step123628⟩, step123629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123630 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step123631 : Forces 17 181 17 [1,3,8,16,13,0,6,0,9,0,10,15,0,14,5,2] [] Required := by
  refine priced 9997 [(769,p 0x42835839ab3662925ca41c99062873103186),(769,p 0x6cd6b0b94a49321071e318a)] ?_
  decide +kernel

theorem step152225 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,0,10,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step152226 : Forces 17 181 18 [1,3,8,17,13,16,6,0,9,0,10,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step152227 : Forces 17 181 18 [1,3,8,0,13,16,6,17,9,0,10,15,0,14,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad68a5282108)] ?_
  decide +kernel

theorem step170991 : Forces 17 181 19 [1,3,8,0,13,16,6,0,9,17,10,15,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d0714830941478c41862083102),(4,p 0x42835841ab1ad5172d0714830841478c41862083102),(12,p 0x42835839ab1ad517290712830841478c41852082902),(8,p 0x84d6b0a92838841858841842082102),(4,p 0x6b5a44841c2108),(2,p 0x1ad6884202108)] ?_
  decide +kernel

theorem step170992 : Forces 17 181 19 [1,3,8,18,13,16,6,0,9,17,10,15,0,14,5,2] [] Required := by
  refine collision 1 5 9 12 42 ?_
  decide +kernel

theorem step170993 : Forces 17 181 19 [1,3,8,0,13,16,6,18,9,17,10,15,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step177712 : Forces 17 181 21 [1,3,8,0,13,16,6,0,9,17,10,15,18,14,5,2] [20] Required := by
  refine priced 282 [(4,p 0x192d0714830941478c41862083102),(4,p 0x172d0714830841478c41862083102),(12,p 0x17290712830841478c41852082902),(8,p 0xa92838841858841842082102),(4,p 0x44841c2108),(2,p 0x84202108)] ?_
  decide +kernel

theorem step177713 : Forces 17 181 21 [1,3,8,20,13,16,6,0,9,17,10,15,18,14,5,2] [] Required := by
  refine collision 0 4 12 14 32 ?_
  decide +kernel

theorem step177714 : Forces 17 181 21 [1,3,8,0,13,16,6,20,9,17,10,15,18,14,5,2] [] Required := by
  refine collision 6 10 11 15 52 ?_
  decide +kernel

theorem step176808 : Forces 17 181 20 [1,3,8,0,13,16,6,0,9,17,10,15,18,14,5,2] [] Required := by
  refine splitGap ?_ step177712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170994 : Forces 17 181 19 [1,3,8,0,13,16,6,0,9,17,10,15,18,14,5,2] [] Required := by
  refine advance 13 15 ?_ step176808
  decide +kernel

theorem step152228 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,17,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step170991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170993⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170995 : Forces 17 181 19 [1,3,8,0,13,16,6,0,9,0,10,15,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step170996 : Forces 17 181 19 [1,3,8,18,13,16,6,0,9,0,10,15,17,14,5,2] [] Required := by
  refine collision 3 5 12 14 31 ?_
  decide +kernel

theorem step170997 : Forces 17 181 19 [1,3,8,0,13,16,6,18,9,0,10,15,17,14,5,2] [] Required := by
  refine collision 4 8 11 16 53 ?_
  decide +kernel

theorem step177715 : Forces 17 181 21 [1,3,8,0,13,16,6,0,9,18,10,15,17,14,5,2] [20] Required := by
  refine priced 282 [(4,p 0x192d0714830941478c41862083102),(4,p 0x172d0714830841478c41862083102),(12,p 0x17290712830841478c41852082902),(8,p 0xa92838841858841842082102),(4,p 0x44841c2108),(2,p 0x84202108)] ?_
  decide +kernel

theorem step177716 : Forces 17 181 21 [1,3,8,20,13,16,6,0,9,18,10,15,17,14,5,2] [] Required := by
  refine collision 1 4 12 14 31 ?_
  decide +kernel

theorem step177717 : Forces 17 181 21 [1,3,8,0,13,16,6,20,9,18,10,15,17,14,5,2] [] Required := by
  refine collision 6 10 11 16 53 ?_
  decide +kernel

theorem step176809 : Forces 17 181 20 [1,3,8,0,13,16,6,0,9,18,10,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step177715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170998 : Forces 17 181 19 [1,3,8,0,13,16,6,0,9,18,10,15,17,14,5,2] [] Required := by
  refine advance 13 15 ?_ step176809
  decide +kernel

theorem step152229 : Forces 17 181 18 [1,3,8,0,13,16,6,0,9,0,10,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step170995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170997⟩, True.intro⟩, step170998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123632 : Forces 17 181 17 [1,3,8,0,13,16,6,0,9,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step152225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152227⟩, True.intro⟩, step152228⟩, True.intro⟩, True.intro⟩, step152229⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123633 : Forces 17 181 17 [1,3,8,0,13,0,6,16,9,0,10,15,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step123634 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,16,10,15,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step123635 : Forces 17 181 17 [1,3,8,0,13,0,6,0,9,0,10,15,16,14,5,2] [] Required := by
  refine priced 5 [(1,p 0x172d49264a0e3c731458841842082102),(1,p 0x14a508420318c)] ?_
  decide +kernel

theorem step98236 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step123630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step123631⟩, True.intro⟩, step123632⟩, True.intro⟩, step123633⟩, True.intro⟩, step123634⟩, True.intro⟩, True.intro⟩, step123635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98237 : Forces 17 181 16 [1,3,8,0,13,0,6,0,9,0,10,0,15,14,5,2] [] Required := by
  refine priced 5 [(1,p 0xd9ac5992d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step78622 : Forces 17 181 15 [1,3,8,0,13,0,6,0,9,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step98231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step98232⟩, True.intro⟩, step98233⟩, True.intro⟩, step98234⟩, True.intro⟩, step98235⟩, True.intro⟩, step98236⟩, step98237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61859 : Forces 17 181 14 [1,3,8,0,13,0,6,0,9,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step78615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78616⟩, True.intro⟩, step78617⟩, True.intro⟩, step78618⟩, True.intro⟩, step78619⟩, True.intro⟩, step78620⟩, step78621⟩, step78622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61860 : Forces 17 181 14 [1,3,8,0,0,13,6,0,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 10007 [(407,p 0x10c30a0c59b3549325a0e29062678e41872083902),(81,p 0x10c2d9ac5992d492a4a0e21061e58841842082102),(488,p 0x10c2d9ac5992d49264a0e21061e58841842082102),(81,p 0x10c2d98c5992d49264a0e21061e58841842082102),(244,p 0x85b64c62cb94a4932107162108),(244,p 0x7db318c14a508420294a)] ?_
  decide +kernel

theorem step61861 : Forces 17 181 14 [1,3,8,0,0,0,6,13,9,0,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(30,p 0x10c30a0c59b314918a40b51caa688e41872083902),(214,p 0x10c30a0c59b314918a40b51caa678c41862083102),(488,p 0x10c309ac599314916a40a51c9a268a41852082902),(366,p 0x8616cd62cc96a48a52099e58a41842082102),(122,p 0x10b6c98c58a5287962108),(121,p 0xeb66318294a1a294a)] ?_
  decide +kernel

end Pure17L181

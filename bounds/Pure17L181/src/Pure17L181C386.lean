import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step79037 : Forces 17 181 15 [1,3,9,0,8,0,6,0,11,0,10,0,0,0,5,2] [14] Required := by
  refine priced 282 [(4,p 0x10c30a0c59b3149325a0e54931478c41862083102),(4,p 0x10c30a0c59b31492e5a0e54831478c41862083102),(12,p 0x10c309cc59b31492e520e4c831478c41852082902),(8,p 0x10c2d98c5992d492a4a0e44731458841842082102),(4,p 0x10b6c98c597294922420e3c63142108),(2,p 0x10b66318294a1084063182108)] ?_
  decide +kernel

theorem step79038 : Forces 17 181 15 [1,3,9,14,8,0,6,0,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x86185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x86185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x21861398b3662925ca41c99062873103186),(8,p 0x8616cc62cc96a495250722398a),(4,p 0x85b64c62cb94a49121071e318a),(2,p 0x85b318c14a508420318c)] ?_
  decide +kernel

theorem step79039 : Forces 17 181 15 [1,3,9,0,8,14,6,0,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 10006 [(541,p 0x86185062cd9aa4992d0714830941478e41872083902),(135,p 0x430b6631664b524a92838841858841842082102),(135,p 0x430b663165cb524992838841858841842082102),(946,p 0x3ed98c60a5284210)] ?_
  decide +kernel

theorem step99107 : Forces 17 181 16 [1,3,9,0,8,0,6,14,11,0,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062cd98a48c5205a8e54931478c41862083102),(4,p 0x86185062cd98a48b5205a8e54831478c41862083102),(12,p 0x86184e62cd98a48b520528e4c831478c41852082902),(8,p 0x430b6631664b524529044731458841842082102),(4,p 0x216d9318b2e52923c63142108),(2,p 0x85b318c14a5063182108)] ?_
  decide +kernel

theorem step99108 : Forces 17 181 16 [1,3,9,15,8,0,6,14,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x430c283166cc52462902d472a498a1cc40c61863083182),(4,p 0x430c283166cc5245a902d472a418a1cc40c61863083182),(12,p 0x10c309cc59b314916a40a51c99062873103186),(8,p 0x2185b318b325a92294822398a),(4,p 0x10b6c98c59729491e318a),(2,p 0x42d98c60a528318c)] ?_
  decide +kernel

theorem step99109 : Forces 17 181 16 [1,3,9,0,8,15,6,14,11,0,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(536,p 0x21861418b366a92314816a38b51888e41872083902),(178,p 0x8616cc62cb96a48a52058841842082102),(1072,p 0x1f6cc6305294),(357,p 0xeb66318)] ?_
  decide +kernel

theorem step99110 : Forces 17 181 16 [1,3,9,0,8,0,6,14,11,15,10,0,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 25 ?_
  decide +kernel

theorem step99111 : Forces 17 181 16 [1,3,9,0,8,0,6,14,11,0,10,15,0,0,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step99112 : Forces 17 181 16 [1,3,9,0,8,0,6,14,11,0,10,0,15,0,5,2] [] Required := by
  refine priced 11 [(1,p 0x42839a84e62cd98a48b5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step99113 : Forces 17 181 16 [1,3,9,0,8,0,6,14,11,0,10,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 15 20 ?_
  decide +kernel

theorem step79040 : Forces 17 181 15 [1,3,9,0,8,0,6,14,11,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99108⟩, True.intro⟩, step99109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99110⟩, True.intro⟩, step99111⟩, step99112⟩, step99113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99114 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,14,10,0,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86185062c6b143189325a0e54931478c41862083102),(4,p 0x86185062c6b1431892e5a0e54831478c41862083102),(12,p 0x86184e62c6b1431892e520e4c831478c41852082902),(8,p 0x430b66316318a2a4a0e44731458841842082102),(4,p 0x216d9318b22420e3c63142108),(2,p 0x85b318c1084063182108)] ?_
  decide +kernel

theorem step99115 : Forces 17 181 16 [1,3,9,15,8,0,6,0,11,14,10,0,0,0,5,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step99116 : Forces 17 181 16 [1,3,9,0,8,15,6,0,11,14,10,0,0,0,5,2] [] Required := by
  refine priced 10007 [(556,p 0x430c28316358a1ac4972d0714830941478e41872083902),(1111,p 0x42db2631644841c2108)] ?_
  decide +kernel

theorem step99117 : Forces 17 181 16 [1,3,9,0,8,0,6,15,11,14,10,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x10c309cc58d62863124c931478a41852082902),(527,p 0x10c2e9ac58c62863124c831468a41852082902),(526,p 0x1d6cc630318c)] ?_
  decide +kernel

theorem step99118 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,14,10,15,0,0,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step124752 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,0,15,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124753 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,14,10,0,15,0,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step124754 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,14,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step152970 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,14,10,0,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step152971 : Forces 17 181 18 [1,3,9,17,8,0,6,16,11,14,10,0,15,0,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step152972 : Forces 17 181 18 [1,3,9,0,8,17,6,16,11,14,10,0,15,0,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step152973 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,14,10,17,15,0,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step152974 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,14,10,0,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124755 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step152970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152971⟩, True.intro⟩, step152972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152973⟩, True.intro⟩, step152974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152975 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,16,15,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x850734839841cb325a0e54931478c41862083102),(4,p 0x850734839841cb2e5a0e54831478c41862083102),(12,p 0x850734839839cb2e520e4c831478c41852082902),(8,p 0x2141cd2a4a0e44731458841842082102),(4,p 0x41ce22420e3c63142108),(2,p 0x41ce1084063182108)] ?_
  decide +kernel

theorem step152976 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,14,10,16,15,0,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step152977 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,14,10,16,15,0,5,2] [] Required := by
  refine collision 4 7 11 13 31 ?_
  decide +kernel

theorem step152978 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,14,10,16,15,0,5,2] [] Required := by
  refine priced 10001 [(385,p 0x10a0e690730839654931478e41872083902),(384,p 0x10a0e69073073964c831478a41852082902)] ?_
  decide +kernel

theorem step152979 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,16,15,17,5,2] [] Required := by
  refine collision 9 11 13 16 24 ?_
  decide +kernel

theorem step124756 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,16,15,0,5,2] [] Required := by
  refine splitGap ?_ step152975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152976⟩, True.intro⟩, step152977⟩, True.intro⟩, step152978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152980 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,0,15,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step152981 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,14,10,0,15,16,5,2] [] Required := by
  refine collision 0 5 12 16 38 ?_
  decide +kernel

theorem step152982 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,14,10,0,15,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152983 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,14,10,0,15,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171227 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,14,10,17,15,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171228 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,14,10,17,15,16,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step171229 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,14,10,17,15,16,5,2] [] Required := by
  refine collision 4 7 11 13 32 ?_
  decide +kernel

theorem step171230 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,14,10,17,15,16,5,2] [] Required := by
  refine collision 7 11 11 15 53 ?_
  decide +kernel

theorem step152984 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,17,15,16,5,2] [] Required := by
  refine splitGap ?_ step171227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171228⟩, True.intro⟩, step171229⟩, True.intro⟩, step171230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124757 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,0,15,16,5,2] [] Required := by
  refine splitGap ?_ step152980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152981⟩, True.intro⟩, step152982⟩, True.intro⟩, step152983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99119 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,14,10,0,15,0,5,2] [] Required := by
  refine splitGap ?_ step124752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124753⟩, True.intro⟩, step124754⟩, True.intro⟩, step124755⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124756⟩, True.intro⟩, step124757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124758 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,0,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step124759 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,14,10,0,0,15,5,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step124760 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,14,10,0,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124761 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,14,10,0,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step152985 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,16,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152986 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,14,10,16,0,15,5,2] [] Required := by
  refine collision 2 4 10 12 26 ?_
  decide +kernel

theorem step152987 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,14,10,16,0,15,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step171231 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,14,10,16,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171232 : Forces 17 181 19 [1,3,9,18,8,0,6,17,11,14,10,16,0,15,5,2] [] Required := by
  refine collision 3 5 10 12 26 ?_
  decide +kernel

theorem step171233 : Forces 17 181 19 [1,3,9,0,8,18,6,17,11,14,10,16,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step171234 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,14,10,16,18,15,5,2] [] Required := by
  refine collision 9 12 12 16 40 ?_
  decide +kernel

theorem step152988 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,14,10,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step171231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171232⟩, True.intro⟩, step171233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171235 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,14,10,16,17,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171236 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,14,10,16,17,15,5,2] [] Required := by
  refine collision 0 5 12 16 39 ?_
  decide +kernel

theorem step171237 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,14,10,16,17,15,5,2] [] Required := by
  refine collision 4 7 12 14 32 ?_
  decide +kernel

theorem step171238 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,14,10,16,17,15,5,2] [] Required := by
  refine collision 7 11 11 15 53 ?_
  decide +kernel

theorem step152989 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,16,17,15,5,2] [] Required := by
  refine splitGap ?_ step171235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171236⟩, True.intro⟩, step171237⟩, True.intro⟩, step171238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124762 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,16,0,15,5,2] [] Required := by
  refine splitGap ?_ step152985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152986⟩, True.intro⟩, step152987⟩, True.intro⟩, step152988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152989⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152990 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,0,16,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step152991 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,14,10,0,16,15,5,2] [] Required := by
  refine collision 0 5 12 16 38 ?_
  decide +kernel

theorem step152992 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,14,10,0,16,15,5,2] [] Required := by
  refine collision 4 7 12 14 31 ?_
  decide +kernel

theorem step171239 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,14,10,0,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21418b1ac50c624631054931478c41862083102),(4,p 0x10a0c58d628631254831478c41862083102),(12,p 0x109cc58d62863124c831478c41852082902),(8,p 0x6cc62c631444731458841842082102),(4,p 0x3263163c63142108),(2,p 0x18c6063182108)] ?_
  decide +kernel

theorem step171240 : Forces 17 181 19 [1,3,9,18,8,0,6,17,11,14,10,0,16,15,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step171241 : Forces 17 181 19 [1,3,9,0,8,18,6,17,11,14,10,0,16,15,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step171242 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,14,10,18,16,15,5,2] [] Required := by
  refine collision 6 9 11 13 34 ?_
  decide +kernel

theorem step152993 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,14,10,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step171239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171240⟩, True.intro⟩, step171241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171242⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171243 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,14,10,17,16,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171244 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,14,10,17,16,15,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step171245 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,14,10,17,16,15,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step171246 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,14,10,17,16,15,5,2] [] Required := by
  refine collision 7 11 11 15 53 ?_
  decide +kernel

theorem step152994 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,14,10,17,16,15,5,2] [] Required := by
  refine splitGap ?_ step171243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171244⟩, True.intro⟩, step171245⟩, True.intro⟩, step171246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124763 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,14,10,0,16,15,5,2] [] Required := by
  refine splitGap ?_ step152990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152991⟩, True.intro⟩, step152992⟩, True.intro⟩, step152993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99120 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,14,10,0,0,15,5,2] [] Required := by
  refine splitGap ?_ step124758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124759⟩, True.intro⟩, step124760⟩, True.intro⟩, step124761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124762⟩, step124763⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79041 : Forces 17 181 15 [1,3,9,0,8,0,6,0,11,14,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step99114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99115⟩, True.intro⟩, step99116⟩, True.intro⟩, step99117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step99118⟩, step99119⟩, step99120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99121 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,14,0,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x86141ac20d59b3149325a0e54931478c41862083102),(4,p 0x86141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x86141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x4309ad6192d492a4a0e44731458841842082102),(4,p 0x109ad697294922420e3c63142108),(2,p 0x426b5a294a1084063182108)] ?_
  decide +kernel

theorem step99122 : Forces 17 181 16 [1,3,9,15,8,0,6,0,11,0,10,14,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 24 ?_
  decide +kernel

theorem step99123 : Forces 17 181 16 [1,3,9,0,8,15,6,0,11,0,10,14,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x430a0d6106acd9aa4992d0714830941478e41872083902),(2,p 0xe9ad68a5284210)] ?_
  decide +kernel

theorem step124764 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x430a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x430a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x430a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x10c26b5864b524529044731458841842082102),(4,p 0x2135ad2e52923c63142108),(2,p 0x2135ad14a5063182108)] ?_
  decide +kernel

theorem step124765 : Forces 17 181 17 [1,3,9,16,8,0,6,15,11,0,10,14,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step124766 : Forces 17 181 17 [1,3,9,0,8,16,6,15,11,0,10,14,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step124767 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,16,10,14,0,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step124768 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,14,16,0,5,2] [] Required := by
  refine priced 10001 [(248,p 0x2141cd20e61072cd9aa48c5205a8e54931478e41872083902),(413,p 0x2141cd20e61072cd98a48b5205a8e4c931478c41862083102),(83,p 0x850734739864b524529044731458a41852082902),(1487,p 0xe7385294)] ?_
  decide +kernel

theorem step124769 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,14,0,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step99124 : Forces 17 181 16 [1,3,9,0,8,0,6,15,11,0,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124765⟩, True.intro⟩, step124766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124767⟩, True.intro⟩, True.intro⟩, step124768⟩, step124769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124770 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,14,0,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x218506b0835635aa325a0e54931478c41862083102),(4,p 0x218506b0835635aa2e5a0e54831478c41862083102),(12,p 0x218506b0735635aa2e520e4c831478c41852082902),(8,p 0x86135ac2a4a0e44731458841842082102),(4,p 0x2135ad22420e3c63142108),(2,p 0x2135ad1084063182108)] ?_
  decide +kernel

theorem step124771 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,15,10,14,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step124772 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,15,10,14,0,0,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step124773 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,15,10,14,0,0,5,2] [] Required := by
  refine priced 4998 [(254,p 0x86141ac20d58e6a86b5254931488e41872083902),(85,p 0x2184d6b06b5644731458a41852082902),(678,p 0x3a6b5a)] ?_
  decide +kernel

theorem step124774 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,14,16,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0e690730839639ca32620e54931478e41872083902),(1,p 0x850734839839cb2e520e4c831468a41852082902)] ?_
  decide +kernel

theorem step152995 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,14,0,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step152996 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,15,10,14,0,16,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step152997 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,15,10,14,0,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step152998 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,15,10,14,0,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171247 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,15,10,14,17,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171248 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,15,10,14,17,16,5,2] [] Required := by
  refine collision 1 5 12 15 38 ?_
  decide +kernel

theorem step171249 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,15,10,14,17,16,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step171250 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,15,10,14,17,16,5,2] [] Required := by
  refine collision 7 11 11 16 54 ?_
  decide +kernel

theorem step152999 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,14,17,16,5,2] [] Required := by
  refine splitGap ?_ step171247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171248⟩, True.intro⟩, step171249⟩, True.intro⟩, step171250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124775 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,14,0,16,5,2] [] Required := by
  refine splitGap ?_ step152995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152996⟩, True.intro⟩, step152997⟩, True.intro⟩, step152998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99125 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,15,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step124770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124771⟩, True.intro⟩, step124772⟩, True.intro⟩, step124773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124774⟩, step124775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99126 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,14,15,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(435,p 0x42839a41cc1ce59b31492e520e4c831478a41852082902),(434,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step124776 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,14,0,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124777 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,0,10,14,0,15,5,2] [] Required := by
  refine collision 3 5 10 12 24 ?_
  decide +kernel

theorem step124778 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,0,10,14,0,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124779 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,0,10,14,0,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step153000 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,14,0,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step153001 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,16,10,14,0,15,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step153002 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,16,10,14,0,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x8506b0835635aa1ad4992d0714830941478e41872083902),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step171251 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,16,10,14,0,15,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171252 : Forces 17 181 19 [1,3,9,18,8,0,6,17,11,16,10,14,0,15,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step171253 : Forces 17 181 19 [1,3,9,0,8,18,6,17,11,16,10,14,0,15,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step171254 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,16,10,14,18,15,5,2] [] Required := by
  refine collision 9 12 12 16 40 ?_
  decide +kernel

theorem step153003 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,16,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step171251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171252⟩, True.intro⟩, step171253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153004 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,14,17,15,5,2] [] Required := by
  refine collision 8 11 12 15 37 ?_
  decide +kernel

theorem step124780 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,16,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step153000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153001⟩, True.intro⟩, step153002⟩, True.intro⟩, step153003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153004⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124781 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,14,16,15,5,2] [] Required := by
  refine priced 9997 [(278,p 0x1b31492e5a0e4c931478e41862083102),(555,p 0x1b31492e5a0e4c931478c41852082902)] ?_
  decide +kernel

theorem step99127 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,14,0,15,5,2] [] Required := by
  refine splitGap ?_ step124776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124777⟩, True.intro⟩, step124778⟩, True.intro⟩, step124779⟩, True.intro⟩, step124780⟩, True.intro⟩, True.intro⟩, step124781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79042 : Forces 17 181 15 [1,3,9,0,8,0,6,0,11,0,10,14,0,0,5,2] [] Required := by
  refine splitGap ?_ step99121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99122⟩, True.intro⟩, step99123⟩, True.intro⟩, step99124⟩, True.intro⟩, step99125⟩, True.intro⟩, True.intro⟩, step99126⟩, step99127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99128 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,0,14,0,5,2] [15] Required := by
  refine priced 282 [(4,p 0x8507350a0c59b3149325a0e54931478c41862083102),(4,p 0x8507350a0c59b31492e5a0e54831478c41862083102),(12,p 0x85073509cc59b31492e520e4c831478c41852082902),(8,p 0x850734d98c5992d492a4a0e44731458841842082102),(4,p 0x10738c98c597294922420e3c63142108),(2,p 0x107386318294a1084063182108)] ?_
  decide +kernel

theorem step99129 : Forces 17 181 16 [1,3,9,15,8,0,6,0,11,0,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a4992d072a498a1cc40c61863083182),(4,p 0x42839a85062cd98a4972d072a418a1cc40c61863083182),(12,p 0x10a0e6a1398b3662925ca41c99062873103186),(8,p 0x42839a6cc62cc96a495250722398a),(4,p 0x839c64c62cb94a49121071e318a),(2,p 0x839c318c14a508420318c)] ?_
  decide +kernel

theorem step99130 : Forces 17 181 16 [1,3,9,0,8,15,6,0,11,0,10,0,14,0,5,2] [] Required := by
  refine priced 9997 [(476,p 0x42839a85062cd9aa4972d0714830941478e41872083902),(476,p 0x2141cd366b165cb524992838841858841842082102),(1429,p 0x39ce18c60a5284210)] ?_
  decide +kernel

theorem step124782 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062cd98a48c5205a8e54931478c41862083102),(4,p 0x42839a85062cd98a48b5205a8e54831478c41862083102),(12,p 0x42839a84e62cd98a48b520528e4c831478c41852082902),(8,p 0x2141cd36631664b524529044731458841842082102),(4,p 0x20e719318b2e52923c63142108),(2,p 0x839c318c14a5063182108)] ?_
  decide +kernel

theorem step124783 : Forces 17 181 17 [1,3,9,16,8,0,6,15,11,0,10,0,14,0,5,2] [] Required := by
  refine priced 282 [(4,p 0x2141cd4283166cc52462902d472a498a1cc40c61863083182),(4,p 0x2141cd4283166cc5245a902d472a418a1cc40c61863083182),(12,p 0x85073509cc59b314916a40a51c99062873103186),(8,p 0x10a0e69b318b325a92294822398a),(4,p 0x10738c98c59729491e318a),(2,p 0x41ce18c60a528318c)] ?_
  decide +kernel

theorem step124784 : Forces 17 181 17 [1,3,9,0,8,16,6,15,11,0,10,0,14,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x10a0e6a1418b3662922d4816a38a51888e41872083902),(2353,p 0x1ce70c6305294),(588,p 0xe7385294)] ?_
  decide +kernel

theorem step124785 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,16,10,0,14,0,5,2] [] Required := by
  refine collision 7 9 9 11 26 ?_
  decide +kernel

theorem step124786 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,16,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step124787 : Forces 17 181 17 [1,3,9,0,8,0,6,15,11,0,10,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 15 21 ?_
  decide +kernel

theorem step99131 : Forces 17 181 16 [1,3,9,0,8,0,6,15,11,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step124782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124783⟩, True.intro⟩, step124784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124785⟩, True.intro⟩, step124786⟩, True.intro⟩, step124787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124788 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,0,14,0,5,2] [16] Required := by
  refine priced 282 [(4,p 0x42839a85062c6b143189325a0e54931478c41862083102),(4,p 0x42839a85062c6b1431892e5a0e54831478c41862083102),(12,p 0x42839a84e62c6b1431892e520e4c831478c41852082902),(8,p 0x2141cd366316318a2a4a0e44731458841842082102),(4,p 0x20e719318b22420e3c63142108),(2,p 0x839c318c1084063182108)] ?_
  decide +kernel

theorem step124789 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,15,10,0,14,0,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step124790 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,15,10,0,14,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x2141cd428316398a1ac4992d0716830a41488e41872083902)] ?_
  decide +kernel

theorem step153005 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,0,14,0,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0e6a1418b1ac50c624631054931478c41862083102),(4,p 0x8507350a0c58d628631254831478c41862083102),(12,p 0x85073509cc58d62863124c831478c41852082902),(8,p 0x42839a6cc62c631444731458841842082102),(4,p 0x41ce3263163c63142108),(2,p 0x41ce18c6063182108)] ?_
  decide +kernel

theorem step153006 : Forces 17 181 18 [1,3,9,17,8,0,6,16,11,15,10,0,14,0,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step153007 : Forces 17 181 18 [1,3,9,0,8,17,6,16,11,15,10,0,14,0,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step153008 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,17,14,0,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step153009 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,0,14,17,5,2] [] Required := by
  refine collision 6 8 13 15 22 ?_
  decide +kernel

theorem step124791 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step153005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153006⟩, True.intro⟩, step153007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153008⟩, True.intro⟩, step153009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124792 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,16,14,0,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step153010 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,0,14,16,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153011 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,15,10,0,14,16,5,2] [] Required := by
  refine collision 1 5 12 16 37 ?_
  decide +kernel

theorem step153012 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,15,10,0,14,16,5,2] [] Required := by
  refine collision 5 7 13 16 23 ?_
  decide +kernel

theorem step153013 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,15,10,0,14,16,5,2] [] Required := by
  refine collision 6 8 13 16 23 ?_
  decide +kernel

theorem step171255 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,15,10,17,14,16,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171256 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,15,10,17,14,16,5,2] [] Required := by
  refine collision 2 5 12 15 35 ?_
  decide +kernel

theorem step171257 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,15,10,17,14,16,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step171258 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,15,10,17,14,16,5,2] [] Required := by
  refine collision 6 9 12 15 35 ?_
  decide +kernel

theorem step153014 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,17,14,16,5,2] [] Required := by
  refine splitGap ?_ step171255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171256⟩, True.intro⟩, step171257⟩, True.intro⟩, step171258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124793 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,0,14,16,5,2] [] Required := by
  refine splitGap ?_ step153010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153011⟩, True.intro⟩, step153012⟩, True.intro⟩, step153013⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153014⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99132 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,15,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step124788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124789⟩, True.intro⟩, step124790⟩, True.intro⟩, step124791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124792⟩, True.intro⟩, step124793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99133 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,15,14,0,5,2] [] Required := by
  refine priced 10005 [(435,p 0x42839a41cc20e59b35492e5a0e4c931478c41862083102),(435,p 0x42839a41cc1ce59b31492e520e4c831478a41852082902),(434,p 0x39ce14a508420318c)] ?_
  decide +kernel

theorem step124794 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,0,14,15,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b3149325a0e54931478c41862083102),(4,p 0x10a0c59b31492e5a0e54831478c41862083102),(12,p 0x109cc59b31492e520e4c831478c41852082902),(8,p 0xd98c5992d492a4a0e44731458841842082102),(4,p 0xc98c597294922420e3c63142108),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step124795 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,0,10,0,14,15,5,2] [] Required := by
  refine collision 1 5 12 16 36 ?_
  decide +kernel

theorem step124796 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,0,10,0,14,15,5,2] [] Required := by
  refine collision 5 7 13 16 22 ?_
  decide +kernel

theorem step124797 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,0,10,0,14,15,5,2] [] Required := by
  refine collision 6 8 13 16 22 ?_
  decide +kernel

theorem step153015 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,0,14,15,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153016 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,16,10,0,14,15,5,2] [] Required := by
  refine collision 2 5 12 15 34 ?_
  decide +kernel

theorem step153017 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,16,10,0,14,15,5,2] [] Required := by
  refine priced 16 [(1,p 0x428316358a1ac4972d0714830941478e41872083902),(2,p 0xc6304210)] ?_
  decide +kernel

theorem step153018 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,16,10,0,14,15,5,2] [] Required := by
  refine collision 6 9 12 15 34 ?_
  decide +kernel

theorem step153019 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,17,14,15,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step124798 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,16,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step153015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153016⟩, True.intro⟩, step153017⟩, True.intro⟩, step153018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124799 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,16,14,15,5,2] [] Required := by
  refine priced 9997 [(278,p 0x1b31492e5a0e4c931478e41862083102),(555,p 0x1b31492e5a0e4c931478c41852082902)] ?_
  decide +kernel

theorem step99134 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,0,14,15,5,2] [] Required := by
  refine splitGap ?_ step124794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124795⟩, True.intro⟩, step124796⟩, True.intro⟩, step124797⟩, True.intro⟩, step124798⟩, True.intro⟩, step124799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79043 : Forces 17 181 15 [1,3,9,0,8,0,6,0,11,0,10,0,14,0,5,2] [] Required := by
  refine splitGap ?_ step99128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99129⟩, True.intro⟩, step99130⟩, True.intro⟩, step99131⟩, True.intro⟩, step99132⟩, True.intro⟩, step99133⟩, True.intro⟩, step99134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99135 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,0,0,14,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e54931478c41862083102),(4,p 0x430a0c59b31492e5a0e54831478c41862083102),(12,p 0x4309cc59b31492e520e4c831478c41852082902),(8,p 0x42d98c5992d492a4a0e44731458841842082102),(4,p 0x36c98c597294922420e3c63142108),(2,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step99136 : Forces 17 181 16 [1,3,9,15,8,0,6,0,11,0,10,0,0,14,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062cd98a4992d072a498a1cc40c61863083182),(4,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(12,p 0x861398b3662925ca41c99062873103186),(8,p 0x216cc62cc96a495250722398a),(4,p 0x1b64c62cb94a49121071e318a),(2,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step99137 : Forces 17 181 16 [1,3,9,0,8,15,6,0,11,0,10,0,0,14,5,2] [] Required := by
  refine collision 5 7 13 16 21 ?_
  decide +kernel

theorem step99138 : Forces 17 181 16 [1,3,9,0,8,0,6,15,11,0,10,0,0,14,5,2] [] Required := by
  refine collision 6 8 13 16 21 ?_
  decide +kernel

theorem step124800 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,0,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e54931478c41862083102),(4,p 0x2185062c6b1431892e5a0e54831478c41862083102),(12,p 0x2184e62c6b1431892e520e4c831478c41852082902),(8,p 0x10b66316318a2a4a0e44731458841842082102),(4,p 0x6d9318b22420e3c63142108),(2,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step124801 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,15,10,0,0,14,5,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step124802 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,15,10,0,0,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x10c28316358a1ac4972d0714830941478e41872083902),(2,p 0x6cc6304210)] ?_
  decide +kernel

theorem step153020 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,0,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631054931478c41862083102),(4,p 0x430a0c58d628631254831478c41862083102),(12,p 0x4309cc58d62863124c831478c41852082902),(8,p 0x216cc62c631444731458841842082102),(4,p 0xdb263163c63142108),(2,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step153021 : Forces 17 181 18 [1,3,9,17,8,0,6,16,11,15,10,0,0,14,5,2] [] Required := by
  refine collision 3 5 9 11 25 ?_
  decide +kernel

theorem step153022 : Forces 17 181 18 [1,3,9,0,8,17,6,16,11,15,10,0,0,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step153023 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,17,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step153024 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,15,10,0,17,14,5,2] [] Required := by
  refine collision 8 11 12 15 36 ?_
  decide +kernel

theorem step124803 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,15,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step153020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153021⟩, True.intro⟩, step153022⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153023⟩, step153024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124804 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,16,0,14,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step153025 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,0,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153026 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,15,10,0,16,14,5,2] [] Required := by
  refine collision 1 5 12 16 37 ?_
  decide +kernel

theorem step153027 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,15,10,0,16,14,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step171259 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,15,10,0,16,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x21418b1ac50c624631054931478c41862083102),(4,p 0x10a0c58d628631254831478c41862083102),(12,p 0x109cc58d62863124c831478c41852082902),(8,p 0x6cc62c631444731458841842082102),(4,p 0x3263163c63142108),(2,p 0x18c6063182108)] ?_
  decide +kernel

theorem step171260 : Forces 17 181 19 [1,3,9,18,8,0,6,17,11,15,10,0,16,14,5,2] [] Required := by
  refine collision 2 5 12 15 35 ?_
  decide +kernel

theorem step171261 : Forces 17 181 19 [1,3,9,0,8,18,6,17,11,15,10,0,16,14,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step171262 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,15,10,18,16,14,5,2] [] Required := by
  refine collision 7 11 11 15 53 ?_
  decide +kernel

theorem step153028 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,15,10,0,16,14,5,2] [] Required := by
  refine splitGap ?_ step171259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171260⟩, True.intro⟩, step171261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171263 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,15,10,17,16,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171264 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,15,10,17,16,14,5,2] [] Required := by
  refine collision 2 5 12 15 35 ?_
  decide +kernel

theorem step171265 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,15,10,17,16,14,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step171266 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,15,10,17,16,14,5,2] [] Required := by
  refine collision 6 9 12 15 35 ?_
  decide +kernel

theorem step153029 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,15,10,17,16,14,5,2] [] Required := by
  refine splitGap ?_ step171263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171264⟩, True.intro⟩, step171265⟩, True.intro⟩, step171266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124805 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,15,10,0,16,14,5,2] [] Required := by
  refine splitGap ?_ step153025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153026⟩, True.intro⟩, step153027⟩, True.intro⟩, step153028⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99139 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,15,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step124800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124801⟩, True.intro⟩, step124802⟩, True.intro⟩, step124803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step124804⟩, step124805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124806 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,15,0,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e54931478c41862083102),(4,p 0x2141ac20d59b31492e5a0e54831478c41862083102),(12,p 0x2141ac1cd59b31492e520e4c831478c41852082902),(8,p 0x109ad6192d492a4a0e44731458841842082102),(4,p 0x1ad697294922420e3c63142108),(2,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step124807 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,0,10,15,0,14,5,2] [] Required := by
  refine collision 2 4 10 12 25 ?_
  decide +kernel

theorem step124808 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,0,10,15,0,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x10a0d6106acd98a4972d0714830941478e41872083902),(3,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step153030 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,0,10,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e54931478c41862083102),(4,p 0x10a0d6106acd98a48b5205a8e54831478c41862083102),(12,p 0x10a0d60e6acd98a48b520528e4c831478c41852082902),(8,p 0x426b5864b524529044731458841842082102),(4,p 0x35ad2e52923c63142108),(2,p 0x35ad14a5063182108)] ?_
  decide +kernel

theorem step153031 : Forces 17 181 18 [1,3,9,17,8,0,6,16,11,0,10,15,0,14,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step153032 : Forces 17 181 18 [1,3,9,0,8,17,6,16,11,0,10,15,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step153033 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,17,10,15,0,14,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step171267 : Forces 17 181 19 [1,3,9,0,8,0,6,16,11,0,10,15,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0xd98a48c5205a8e54931478c41862083102),(4,p 0xd98a48b5205a8e54831478c41862083102),(12,p 0xd98a48b520528e4c831478c41852082902),(8,p 0x64b524529044731458841842082102),(4,p 0x2e52923c63142108),(2,p 0x14a5063182108)] ?_
  decide +kernel

theorem step171268 : Forces 17 181 19 [1,3,9,18,8,0,6,16,11,0,10,15,17,14,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step171269 : Forces 17 181 19 [1,3,9,0,8,18,6,16,11,0,10,15,17,14,5,2] [] Required := by
  refine collision 5 9 11 15 51 ?_
  decide +kernel

theorem step171270 : Forces 17 181 19 [1,3,9,0,8,0,6,16,11,18,10,15,17,14,5,2] [] Required := by
  refine collision 6 10 11 15 51 ?_
  decide +kernel

theorem step153034 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,0,10,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step171267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171268⟩, True.intro⟩, step171269⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124809 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step153030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153031⟩, True.intro⟩, step153032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153033⟩, True.intro⟩, True.intro⟩, step153034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153035 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,15,0,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e54931478c41862083102),(4,p 0x8506b0835635aa2e5a0e54831478c41862083102),(12,p 0x8506b0735635aa2e520e4c831478c41852082902),(8,p 0x2135ac2a4a0e44731458841842082102),(4,p 0x35ad22420e3c63142108),(2,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step153036 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,16,10,15,0,14,5,2] [] Required := by
  refine collision 3 5 10 12 25 ?_
  decide +kernel

theorem step153037 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,16,10,15,0,14,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step171271 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,16,10,15,0,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5454931478c41862083102),(4,p 0x10a0d6106ac6b5454831478c41862083102),(12,p 0x10a0d60e6ac6b544c831478c41852082902),(8,p 0x426b5844731458841842082102),(4,p 0x6b5a3c63142108),(2,p 0x1ad6863182108)] ?_
  decide +kernel

theorem step171272 : Forces 17 181 19 [1,3,9,18,8,0,6,17,11,16,10,15,0,14,5,2] [] Required := by
  refine collision 3 5 9 11 26 ?_
  decide +kernel

theorem step171273 : Forces 17 181 19 [1,3,9,0,8,18,6,17,11,16,10,15,0,14,5,2] [] Required := by
  refine collision 5 8 9 12 41 ?_
  decide +kernel

theorem step171274 : Forces 17 181 19 [1,3,9,0,8,0,6,17,11,16,10,15,18,14,5,2] [] Required := by
  refine collision 8 11 12 15 37 ?_
  decide +kernel

theorem step153038 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,16,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step171271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171272⟩, True.intro⟩, step171273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171275 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,16,10,15,17,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171276 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,16,10,15,17,14,5,2] [] Required := by
  refine collision 1 5 12 16 38 ?_
  decide +kernel

theorem step171277 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,16,10,15,17,14,5,2] [] Required := by
  refine collision 4 7 11 13 32 ?_
  decide +kernel

theorem step171278 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,16,10,15,17,14,5,2] [] Required := by
  refine collision 6 10 11 15 51 ?_
  decide +kernel

theorem step153039 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,15,17,14,5,2] [] Required := by
  refine splitGap ?_ step171275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171276⟩, True.intro⟩, step171277⟩, True.intro⟩, step171278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124810 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,16,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step153035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153036⟩, True.intro⟩, step153037⟩, True.intro⟩, step153038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153040 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,0,10,15,16,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e54931478c41862083102),(4,p 0x1b31492e5a0e54831478c41862083102),(12,p 0x1b31492e520e4c831478c41852082902),(8,p 0x192d492a4a0e44731458841842082102),(4,p 0x17294922420e3c63142108),(2,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step153041 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,0,10,15,16,14,5,2] [] Required := by
  refine collision 1 5 12 16 37 ?_
  decide +kernel

theorem step153042 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,0,10,15,16,14,5,2] [] Required := by
  refine collision 4 7 11 13 31 ?_
  decide +kernel

theorem step153043 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,0,10,15,16,14,5,2] [] Required := by
  refine priced 10004 [(323,p 0xd98a48b5205a8e4c931478c41862083102),(645,p 0xc98a48b520528e4c831468a41852082902),(645,p 0xa528318c)] ?_
  decide +kernel

theorem step171279 : Forces 17 181 19 [1,3,9,0,8,0,6,0,11,17,10,15,16,14,5,2] [18] Required := by
  refine priced 282 [(4,p 0x325a0e54931478c41862083102),(4,p 0x2e5a0e54831478c41862083102),(12,p 0x2e520e4c831478c41852082902),(8,p 0x2a4a0e44731458841842082102),(4,p 0x22420e3c63142108),(2,p 0x1084063182108)] ?_
  decide +kernel

theorem step171280 : Forces 17 181 19 [1,3,9,18,8,0,6,0,11,17,10,15,16,14,5,2] [] Required := by
  refine collision 2 5 12 15 35 ?_
  decide +kernel

theorem step171281 : Forces 17 181 19 [1,3,9,0,8,18,6,0,11,17,10,15,16,14,5,2] [] Required := by
  refine priced 9997 [(714,p 0x172d0712830941478e41862083102),(1429,p 0x4210)] ?_
  decide +kernel

theorem step171282 : Forces 17 181 19 [1,3,9,0,8,0,6,18,11,17,10,15,16,14,5,2] [] Required := by
  refine collision 6 9 12 15 35 ?_
  decide +kernel

theorem step153044 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,17,10,15,16,14,5,2] [] Required := by
  refine splitGap ?_ step171279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171280⟩, True.intro⟩, step171281⟩, True.intro⟩, step171282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124811 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,15,16,14,5,2] [] Required := by
  refine splitGap ?_ step153040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153041⟩, True.intro⟩, step153042⟩, True.intro⟩, step153043⟩, True.intro⟩, step153044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99140 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,15,0,14,5,2] [] Required := by
  refine splitGap ?_ step124806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124807⟩, True.intro⟩, step124808⟩, True.intro⟩, step124809⟩, True.intro⟩, step124810⟩, True.intro⟩, True.intro⟩, step124811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124812 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,0,15,14,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0c59b3149325a0e54931478c41862083102),(4,p 0x10a0c59b31492e5a0e54831478c41862083102),(12,p 0x109cc59b31492e520e4c831478c41852082902),(8,p 0xd98c5992d492a4a0e44731458841842082102),(4,p 0xc98c597294922420e3c63142108),(2,p 0x6318294a1084063182108)] ?_
  decide +kernel

theorem step124813 : Forces 17 181 17 [1,3,9,16,8,0,6,0,11,0,10,0,15,14,5,2] [] Required := by
  refine collision 1 5 12 16 36 ?_
  decide +kernel

theorem step124814 : Forces 17 181 17 [1,3,9,0,8,16,6,0,11,0,10,0,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x85062cd98a4972d0714830941478e41872083902),(3,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step153045 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,0,10,0,15,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062cd98a48c5205a8e54931478c41862083102),(4,p 0x85062cd98a48b5205a8e54831478c41862083102),(12,p 0x84e62cd98a48b520528e4c831478c41852082902),(8,p 0x36631664b524529044731458841842082102),(4,p 0x19318b2e52923c63142108),(2,p 0x318c14a5063182108)] ?_
  decide +kernel

theorem step153046 : Forces 17 181 18 [1,3,9,17,8,0,6,16,11,0,10,0,15,14,5,2] [] Required := by
  refine collision 2 5 12 15 34 ?_
  decide +kernel

theorem step153047 : Forces 17 181 18 [1,3,9,0,8,17,6,16,11,0,10,0,15,14,5,2] [] Required := by
  refine priced 10003 [(417,p 0x10a0c59b314916a40b51c78e41862083102),(833,p 0x3663165cb52458841842082102),(2083,p 0xc6305294)] ?_
  decide +kernel

theorem step153048 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,17,10,0,15,14,5,2] [] Required := by
  refine collision 7 9 9 11 27 ?_
  decide +kernel

theorem step153049 : Forces 17 181 18 [1,3,9,0,8,0,6,16,11,0,10,17,15,14,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step124815 : Forces 17 181 17 [1,3,9,0,8,0,6,16,11,0,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step153045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153046⟩, True.intro⟩, step153047⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153048⟩, True.intro⟩, step153049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153050 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,0,15,14,5,2] [17] Required := by
  refine priced 282 [(4,p 0x85062c6b143189325a0e54931478c41862083102),(4,p 0x85062c6b1431892e5a0e54831478c41862083102),(12,p 0x84e62c6b1431892e520e4c831478c41852082902),(8,p 0x366316318a2a4a0e44731458841842082102),(4,p 0x19318b22420e3c63142108),(2,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step153051 : Forces 17 181 18 [1,3,9,17,8,0,6,0,11,16,10,0,15,14,5,2] [] Required := by
  refine collision 2 5 12 15 34 ?_
  decide +kernel

theorem step153052 : Forces 17 181 18 [1,3,9,0,8,17,6,0,11,16,10,0,15,14,5,2] [] Required := by
  refine priced 16 [(1,p 0x428316358a1ac4972d0714830941478e41872083902),(2,p 0xc6304210)] ?_
  decide +kernel

theorem step153053 : Forces 17 181 18 [1,3,9,0,8,0,6,17,11,16,10,0,15,14,5,2] [] Required := by
  refine collision 6 9 12 15 34 ?_
  decide +kernel

theorem step153054 : Forces 17 181 18 [1,3,9,0,8,0,6,0,11,16,10,17,15,14,5,2] [] Required := by
  refine collision 8 10 10 12 27 ?_
  decide +kernel

theorem step124816 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,16,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step153050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153051⟩, True.intro⟩, step153052⟩, True.intro⟩, step153053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step124817 : Forces 17 181 17 [1,3,9,0,8,0,6,0,11,0,10,16,15,14,5,2] [] Required := by
  refine priced 9998 [(333,p 0x1b31492e5a0e4c931478e41862083102),(667,p 0x192d492a4a0e44731458a41852082902),(2000,p 0x14a508420318c)] ?_
  decide +kernel

theorem step99141 : Forces 17 181 16 [1,3,9,0,8,0,6,0,11,0,10,0,15,14,5,2] [] Required := by
  refine splitGap ?_ step124812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step124813⟩, True.intro⟩, step124814⟩, True.intro⟩, step124815⟩, True.intro⟩, step124816⟩, True.intro⟩, step124817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79044 : Forces 17 181 15 [1,3,9,0,8,0,6,0,11,0,10,0,0,14,5,2] [] Required := by
  refine splitGap ?_ step99135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99136⟩, True.intro⟩, step99137⟩, True.intro⟩, step99138⟩, True.intro⟩, step99139⟩, True.intro⟩, step99140⟩, step99141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62104 : Forces 17 181 14 [1,3,9,0,8,0,6,0,11,0,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step79037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79038⟩, True.intro⟩, step79039⟩, True.intro⟩, step79040⟩, True.intro⟩, step79041⟩, True.intro⟩, step79042⟩, step79043⟩, step79044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39591 : Forces 17 181 13 [1,3,9,0,8,0,6,0,11,0,10,0,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step62104
  decide +kernel

theorem step20324 : Forces 17 181 12 [1,3,9,0,8,0,6,0,11,0,10,0,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step39591
  decide +kernel

end Pure17L181

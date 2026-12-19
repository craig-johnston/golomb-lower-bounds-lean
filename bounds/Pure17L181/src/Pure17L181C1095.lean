import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90370 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624cae51cc4cf34618830c2),(4,p 0x861418b1ac50c624bae51cc44f34618830c2),(12,p 0x861398b1ac50c624baa49cc44f34518828c2),(8,p 0x42d98c58c628aa641cc3cb24418820c2),(4,p 0x1b64c62c8a239cc3491c318818c2),(2,p 0x1b318c2239ce2c91c318818c2)] ?_
  decide +kernel

theorem step90371 : Forces 17 181 15 [1,3,14,0,0,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6111ce7162108)] ?_
  decide +kernel

theorem step113637 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631265728e626394834618830c2),(4,p 0x430a0c58d62863125d728e622394834618830c2),(12,p 0x4309cc58d62863125d524e622394834518828c2),(8,p 0x216cc62c631455320e61e294824418820c2),(4,p 0x36c98c591447398314a1c318818c2),(2,p 0x36631844739c294a1c318818c2)] ?_
  decide +kernel

theorem step113638 : Forces 17 181 16 [1,3,15,14,0,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631844739c294a)] ?_
  decide +kernel

theorem step113639 : Forces 17 181 16 [1,3,0,14,15,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(492,p 0x2185062c7314318932b94730939439c834618830c2),(164,p 0x85b318b18c5154c839839ca24418820c2),(164,p 0x2164c62c9a239cc24318818c2),(819,p 0x1d64c62c99e39cc1c318818c2)] ?_
  decide +kernel

theorem step144017 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144018 : Forces 17 181 17 [1,3,16,14,0,9,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144019 : Forces 17 181 17 [1,3,0,14,16,9,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step144020 : Forces 17 181 17 [1,3,0,14,0,9,15,16,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x430a0c58e6286312318826394834618830c2),(833,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step144021 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144022 : Forces 17 181 17 [1,3,0,14,0,9,15,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113640 : Forces 17 181 16 [1,3,0,14,0,9,15,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144018⟩, True.intro⟩, step144019⟩, True.intro⟩, True.intro⟩, step144020⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144021⟩, step144022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113641 : Forces 17 181 16 [1,3,0,14,0,9,0,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(508,p 0x2185062c7314318918c41728e626394834618830c2),(396,p 0x85b318b18c51320e61e314824418820c2),(56,p 0x85b318b18c51320e61e294824418820c2),(113,p 0x42c98c5911ce61a294824418820c2),(170,p 0xdb263163c7398314a1c318818c2)] ?_
  decide +kernel

theorem step113642 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,12,8,15,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x10a0d6106ac735465728e622394834618830c2),(666,p 0x1ad6913c7398314a1c318818c2),(667,p 0x2239ce)] ?_
  decide +kernel

theorem step113643 : Forces 17 181 16 [1,3,0,14,0,9,0,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58e62863125d728e622394834618830c2),(476,p 0x74c62c63145d320e61e314824418820c2),(477,p 0x3263164cf1ce61a29481c318818c2)] ?_
  decide +kernel

theorem step90372 : Forces 17 181 15 [1,3,0,14,0,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113638⟩, True.intro⟩, step113639⟩, True.intro⟩, step113640⟩, step113641⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113642⟩, step113643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90373 : Forces 17 181 15 [1,3,0,0,14,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(492,p 0x430a0c58e628631265728e612728f34618830c2),(164,p 0x216cc62c631455320e60e728d24418820c2),(164,p 0x859318b2688e730b24318818c2),(819,p 0x759318b2678e730b1c318818c2),(492,p 0x739c2108)] ?_
  decide +kernel

theorem step113644 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step113645 : Forces 17 181 16 [1,3,15,0,0,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step144023 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144024 : Forces 17 181 17 [1,3,16,15,0,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step166764 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step166765 : Forces 17 181 18 [1,3,17,15,16,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step166766 : Forces 17 181 18 [1,3,0,15,16,9,14,17,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step166767 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,12,8,17,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 25 ?_
  decide +kernel

theorem step166768 : Forces 17 181 18 [1,3,0,15,16,9,14,0,10,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144025 : Forces 17 181 17 [1,3,0,15,16,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166767⟩, step166768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144026 : Forces 17 181 17 [1,3,0,15,0,9,14,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 30 ?_
  decide +kernel

theorem step144027 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835435a9325a0e2d0626414834618830c2),(513,p 0x1ad689420314a1c318818c2),(769,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step144028 : Forces 17 181 17 [1,3,0,15,0,9,14,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113646 : Forces 17 181 16 [1,3,0,15,0,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144024⟩, True.intro⟩, step144025⟩, True.intro⟩, True.intro⟩, step144026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144027⟩, step144028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113647 : Forces 17 181 16 [1,3,0,0,15,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 40 [(2,p 0x2185062c73143189325a0e290612828f34618830c2),(1,p 0x2164c62c990838b24318818c2),(1,p 0x1d64c62c990838b1c318818c2),(3,p 0x759318b12840b1c318818c2)] ?_
  decide +kernel

theorem step113648 : Forces 17 181 16 [1,3,0,0,0,9,14,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step113649 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,12,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113650 : Forces 17 181 16 [1,3,0,0,0,9,14,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 10006 [(556,p 0x10a0c58d628631264b41c520c4cf34618830c2),(1111,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step90374 : Forces 17 181 15 [1,3,0,0,0,9,14,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113645⟩, step113646⟩, step113647⟩, True.intro⟩, True.intro⟩, step113648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113649⟩, step113650⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90375 : Forces 17 181 15 [1,3,0,0,0,9,0,14,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(25,p 0x430a0c5906286b1231882e59cc55134618830c2),(153,p 0x430a0c58f628631231882e59cc4d134618830c2),(305,p 0x430a0c58e628631231882e51cc44f34618830c2),(535,p 0x10b66316318a2641cc3cd24418820c2),(51,p 0x6d9318b2239cc3491c318818c2),(280,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step90376 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,12,8,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90377 : Forces 17 181 15 [1,3,0,0,0,9,0,0,10,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71675 : Forces 17 181 14 [1,3,0,0,0,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90371⟩, step90372⟩, step90373⟩, True.intro⟩, step90374⟩, step90375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90376⟩, step90377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53591 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71675
  decide +kernel

theorem step53592 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,8,12,0,6,5,2] [] Required := by
  refine priced 10003 [(301,p 0x8506b0835674c524cae51cc4cf34618830c2),(301,p 0x8506b083566cc524cae51cc44f34618830c2),(100,p 0x8506b083566cc524baa49cc44f34518828c2),(50,p 0x8506b0735664c524ba649cc3cd2c418820c2),(75,p 0x1ad68a52889e39cc2c91c318818c2),(326,p 0xa52889e39cc2c91c318818c2),(75,p 0x294a2239ce2c91c318818c2),(251,p 0x739c2108)] ?_
  decide +kernel

theorem step53593 : Forces 17 181 13 [1,3,0,0,0,9,0,0,10,0,8,0,12,6,5,2] [] Required := by
  refine priced 10004 [(69,p 0x42831684e524cae59cc4d134618830c2),(343,p 0x4283166cc524baa49cc44f34618830c2),(207,p 0x42831664b524ba649cc3cd24418820c2),(343,p 0x3663165ca5249a239cc34b1c318818c2),(584,p 0x63185ca5249a239cc34b1c318818c2),(344,p 0x63185ca5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step12020 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a32cae59cc4d134618830c2),(741,p 0x10b66316318a2eaa241cc3cd24418820c2),(370,p 0x6d9318b2a89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step12021 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,8,10,0,6,5,2] [] Required := by
  refine priced 9998 [(51,p 0x10a0d6106ad0b2cae51cc4d134618830c2),(153,p 0x10a0d6106aceb2cae51cc4cf34618830c2),(102,p 0x10a0d6106acdb2cae51cc4cf34618830c2),(153,p 0x10a0d6106acdb2cae51cc44f34618830c2),(230,p 0x10a0d6106acdb2bae51cc44f34618830c2),(25,p 0x10a0d6106acdb2baa49cc44f34518828c2),(408,p 0xd6b4aa689e39cc2c91c318818c2),(256,p 0x154d11ce71218c6),(51,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step12022 : Forces 17 181 11 [1,3,0,0,0,9,0,0,0,0,8,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x85062d0b2cae51cc4cf34618830c2),(51,p 0x85062cdb2bae51cc44f34618830c2),(100,p 0x84f62ccb2bae49cc44f34518828c2),(244,p 0x84e62ccb2baa49cc44f34518828c2),(99,p 0x84e62ccb2baa49cc44f2c518828c2),(300,p 0x74c62ccaeaa641cc3cd24418820c2),(191,p 0x64c62cbaa9a239cc34b24318818c2),(4,p 0x64c62cbaa9a239cc34b1c318818c2),(4,p 0x64c62cbaa8a239cc34b1c318818c2),(144,p 0x64c62cbaa8a239cc3491c318818c2),(78,p 0x318c2a9a239ce2c91c318818c2),(27,p 0x631855344739c59218c6)] ?_
  decide +kernel

theorem step12023 : Forces 17 181 11 [1,3,0,0,0,0,9,0,0,0,8,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x2185062cdb2c9683954cf34618830c2),(4,p 0x2185062cdb2b96839544f34618830c2),(12,p 0x2184e62cdb2b94839344f34518828c2),(8,p 0x216cc62ccaea9283913cb24418820c2),(4,p 0x1b64c62cbaa890838f3491c318818c2),(2,p 0x1b318c2a990840d2c91c318818c2)] ?_
  decide +kernel

theorem step12024 : Forces 17 181 11 [1,3,10,0,0,0,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step53594 : Forces 17 181 13 [1,3,0,10,0,0,9,0,0,0,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d964b41caa6394834618830c2),(4,p 0x10c283166d95cb41caa2394834618830c2),(12,p 0x10c273166d95ca41c9a2394834518828c2),(8,p 0x10b6631665754941c89e294824418820c2),(4,p 0x36c98c59755121071e314a1c318818c2),(2,p 0x36631855321081a294a1c318818c2)] ?_
  decide +kernel

theorem step53595 : Forces 17 181 13 [1,3,12,10,0,0,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(18,p 0x861418b3adb25a0e55320a41051872883942),(114,p 0x861418b36db25a0e5531ca40e51872883942),(18,p 0x861418b36cb25a0e5531ca40e51872883942),(246,p 0x861398b36cae520e55118a40c51862883142),(13,p 0x861398b36cae520e4d118a40c51852882942),(42,p 0x85d358b32bae4a0e44f18a40a51852882942),(464,p 0x2174d62ccaea9283913c52902946),(41,p 0x216cd62ccaea9283913c52902946),(5,p 0x1d6cc62ccaa990838f3452902946),(36,p 0x1b6cc62ccaa990838f3452902946),(5,p 0x1b6cc62cbaa990838f3452902946),(39,p 0x1b64c62cbaa990838f3452902946),(4,p 0x36c98c59755321071e314a),(41,p 0x36c98c59755321071e294a),(91,p 0x36c98c5974d121071a294a),(5,p 0x36c98c5954d121071a294a),(986,p 0x36631855321081a294a),(135,p 0x18c6154c8420318c)] ?_
  decide +kernel

theorem step53596 : Forces 17 181 13 [1,3,0,10,12,0,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 9998 [(88,p 0x861418b3ecb25a0e54931441883c718838c2),(531,p 0x861418b36cae5a0e4c8314398834618830c2),(89,p 0x861398b32cae520e4c8314398834518828c2),(88,p 0x85b318b32baa4a0e44731431882c518828c2),(89,p 0x85b318b32baa4a0e44731431882c418820c2),(88,p 0x18c6154c8420318c),(797,p 0xaa64210),(88,p 0x2a4a52)] ?_
  decide +kernel

theorem step90378 : Forces 17 181 15 [1,3,0,10,0,12,9,0,0,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36cb25a0e290626394834618830c2),(4,p 0x861418b36cae5a0e290622394834618830c2),(12,p 0x861398b36cae520e250622394834518828c2),(8,p 0x85b318b32baa4a0e21061e294824418820c2),(4,p 0xdb263165d544841c314a1c318818c2),(2,p 0xd98c6154c8420294a1c318818c2)] ?_
  decide +kernel

theorem step90379 : Forces 17 181 15 [1,3,14,10,0,12,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6154c8420294a)] ?_
  decide +kernel

theorem step90380 : Forces 17 181 15 [1,3,0,10,14,12,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(172,p 0x430a0c59d6592d0714830941442083c718838c2),(173,p 0x430a0c59b6572d0714830941442083c618830c2),(345,p 0x2185062cdb2b96838a418420a34618830c2),(172,p 0x10b663166574c941c420c24418820c2)] ?_
  decide +kernel

theorem step113651 : Forces 17 181 16 [1,3,0,10,0,12,9,14,0,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step113652 : Forces 17 181 16 [1,3,15,10,0,12,9,14,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step113653 : Forces 17 181 16 [1,3,0,10,15,12,9,14,0,0,8,0,0,6,5,2] [] Required := by
  refine priced 10001 [(227,p 0x10c283166d9312816938a4984a4a34618830c2),(455,p 0x861418b36c96940b49c524c34618830c2),(227,p 0x42d98c5995ca4a04a4e24418820c2)] ?_
  decide +kernel

theorem step144029 : Forces 17 181 17 [1,3,0,10,0,12,9,14,15,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144030 : Forces 17 181 17 [1,3,16,10,0,12,9,14,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 29 ?_
  decide +kernel

theorem step144031 : Forces 17 181 17 [1,3,0,10,16,12,9,14,15,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step166769 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166770 : Forces 17 181 18 [1,3,17,10,0,12,9,14,15,16,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 10 31 ?_
  decide +kernel

theorem step166771 : Forces 17 181 18 [1,3,0,10,17,12,9,14,15,16,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 39 ?_
  decide +kernel

theorem step175619 : Forces 17 181 19 [1,3,0,10,0,12,9,14,15,16,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175620 : Forces 17 181 19 [1,3,18,10,0,12,9,14,15,16,8,17,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 31 ?_
  decide +kernel

theorem step175621 : Forces 17 181 19 [1,3,0,10,18,12,9,14,15,16,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 39 ?_
  decide +kernel

theorem step175622 : Forces 17 181 19 [1,3,0,10,0,12,9,14,15,16,8,17,18,6,5,2] [] Required := by
  refine collision 8 10 12 16 31 ?_
  decide +kernel

theorem step166772 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,16,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175620⟩, True.intro⟩, step175621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166773 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,16,8,0,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144032 : Forces 17 181 17 [1,3,0,10,0,12,9,14,15,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166770⟩, True.intro⟩, step166771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166772⟩, step166773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166774 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166775 : Forces 17 181 18 [1,3,17,10,0,12,9,14,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166776 : Forces 17 181 18 [1,3,0,10,17,12,9,14,15,0,8,16,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step175623 : Forces 17 181 19 [1,3,0,10,0,12,9,14,15,17,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175624 : Forces 17 181 19 [1,3,18,10,0,12,9,14,15,17,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 8 10 32 ?_
  decide +kernel

theorem step175625 : Forces 17 181 19 [1,3,0,10,18,12,9,14,15,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 8 11 40 ?_
  decide +kernel

theorem step175626 : Forces 17 181 19 [1,3,0,10,0,12,9,14,15,17,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 15 29 ?_
  decide +kernel

theorem step166777 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,17,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175624⟩, True.intro⟩, step175625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166778 : Forces 17 181 18 [1,3,0,10,0,12,9,14,15,0,8,16,17,6,5,2] [] Required := by
  refine collision 6 8 12 14 23 ?_
  decide +kernel

theorem step144033 : Forces 17 181 17 [1,3,0,10,0,12,9,14,15,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166775⟩, True.intro⟩, step166776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166777⟩, True.intro⟩, True.intro⟩, step166778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144034 : Forces 17 181 17 [1,3,0,10,0,12,9,14,15,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113654 : Forces 17 181 16 [1,3,0,10,0,12,9,14,15,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144030⟩, True.intro⟩, step144031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144032⟩, True.intro⟩, step144033⟩, step144034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113655 : Forces 17 181 16 [1,3,0,10,0,12,9,14,0,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step113656 : Forces 17 181 16 [1,3,0,10,0,12,9,14,0,0,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step113657 : Forces 17 181 16 [1,3,0,10,0,12,9,14,0,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90381 : Forces 17 181 15 [1,3,0,10,0,12,9,14,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113652⟩, True.intro⟩, step113653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113654⟩, step113655⟩, True.intro⟩, step113656⟩, step113657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113658 : Forces 17 181 16 [1,3,0,10,0,12,9,0,14,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113659 : Forces 17 181 16 [1,3,15,10,0,12,9,0,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step113660 : Forces 17 181 16 [1,3,0,10,15,12,9,0,14,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x2185062ce98a4992d0716830941442083c718838c2),(445,p 0x10c283166cc524b96838a418420a34618830c2),(222,p 0x85b318b325a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step144035 : Forces 17 181 17 [1,3,0,10,0,12,9,15,14,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144036 : Forces 17 181 17 [1,3,16,10,0,12,9,15,14,0,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 29 ?_
  decide +kernel

theorem step144037 : Forces 17 181 17 [1,3,0,10,16,12,9,15,14,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 38 ?_
  decide +kernel

theorem step144038 : Forces 17 181 17 [1,3,0,10,0,12,9,15,14,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step144039 : Forces 17 181 17 [1,3,0,10,0,12,9,15,14,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144040 : Forces 17 181 17 [1,3,0,10,0,12,9,15,14,0,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step113661 : Forces 17 181 16 [1,3,0,10,0,12,9,15,14,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144036⟩, True.intro⟩, step144037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144038⟩, True.intro⟩, step144039⟩, step144040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144041 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144042 : Forces 17 181 17 [1,3,16,10,0,12,9,0,14,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step144043 : Forces 17 181 17 [1,3,0,10,16,12,9,0,14,15,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step144044 : Forces 17 181 17 [1,3,0,10,0,12,9,16,14,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step166779 : Forces 17 181 18 [1,3,0,10,0,12,9,0,14,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166780 : Forces 17 181 18 [1,3,17,10,0,12,9,0,14,15,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166781 : Forces 17 181 18 [1,3,0,10,17,12,9,0,14,15,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step175627 : Forces 17 181 19 [1,3,0,10,0,12,9,17,14,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175628 : Forces 17 181 19 [1,3,18,10,0,12,9,17,14,15,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 31 ?_
  decide +kernel

theorem step175629 : Forces 17 181 19 [1,3,0,10,18,12,9,17,14,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175630 : Forces 17 181 19 [1,3,0,10,0,12,9,17,14,15,8,16,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166782 : Forces 17 181 18 [1,3,0,10,0,12,9,17,14,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175628⟩, True.intro⟩, step175629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166783 : Forces 17 181 18 [1,3,0,10,0,12,9,0,14,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144045 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166780⟩, True.intro⟩, step166781⟩, True.intro⟩, True.intro⟩, step166782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144046 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,15,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 16 29 ?_
  decide +kernel

theorem step113662 : Forces 17 181 16 [1,3,0,10,0,12,9,0,14,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144042⟩, True.intro⟩, step144043⟩, True.intro⟩, True.intro⟩, step144044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144045⟩, step144046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144047 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,0,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144048 : Forces 17 181 17 [1,3,16,10,0,12,9,0,14,0,8,15,0,6,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10a0d6106acd98a49729071283111ca40c51862883142),(1072,p 0x84d6b0b96a49321071a2948),(2142,p 0x14a508420294a)] ?_
  decide +kernel

theorem step144049 : Forces 17 181 17 [1,3,0,10,16,12,9,0,14,0,8,15,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step166784 : Forces 17 181 18 [1,3,0,10,0,12,9,16,14,0,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166785 : Forces 17 181 18 [1,3,17,10,0,12,9,16,14,0,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 7 9 30 ?_
  decide +kernel

theorem step166786 : Forces 17 181 18 [1,3,0,10,17,12,9,16,14,0,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 6 9 39 ?_
  decide +kernel

theorem step166787 : Forces 17 181 18 [1,3,0,10,0,12,9,16,14,17,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166788 : Forces 17 181 18 [1,3,0,10,0,12,9,16,14,0,8,15,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144050 : Forces 17 181 17 [1,3,0,10,0,12,9,16,14,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166785⟩, True.intro⟩, step166786⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166787⟩, True.intro⟩, True.intro⟩, step166788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166789 : Forces 17 181 18 [1,3,0,10,0,12,9,0,14,16,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166790 : Forces 17 181 18 [1,3,17,10,0,12,9,0,14,16,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 30 ?_
  decide +kernel

theorem step166791 : Forces 17 181 18 [1,3,0,10,17,12,9,0,14,16,8,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 39 ?_
  decide +kernel

theorem step166792 : Forces 17 181 18 [1,3,0,10,0,12,9,17,14,16,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step166793 : Forces 17 181 18 [1,3,0,10,0,12,9,0,14,16,8,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 16 30 ?_
  decide +kernel

theorem step144051 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,16,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166790⟩, True.intro⟩, step166791⟩, True.intro⟩, True.intro⟩, step166792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144052 : Forces 17 181 17 [1,3,0,10,0,12,9,0,14,0,8,15,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113663 : Forces 17 181 16 [1,3,0,10,0,12,9,0,14,0,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144048⟩, True.intro⟩, step144049⟩, True.intro⟩, True.intro⟩, step144050⟩, True.intro⟩, step144051⟩, True.intro⟩, True.intro⟩, step144052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113664 : Forces 17 181 16 [1,3,0,10,0,12,9,0,14,0,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90382 : Forces 17 181 15 [1,3,0,10,0,12,9,0,14,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113659⟩, True.intro⟩, step113660⟩, True.intro⟩, True.intro⟩, step113661⟩, True.intro⟩, step113662⟩, True.intro⟩, step113663⟩, step113664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113665 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e290626394834618830c2),(4,p 0x430a0c58d628cae5a0e290622394834618830c2),(12,p 0x4309cc58d628cae520e250622394834518828c2),(8,p 0x42d98c58c628baa4a0e21061e294824418820c2),(4,p 0x36c98c59544841c314a1c318818c2),(2,p 0x3663184c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113666 : Forces 17 181 16 [1,3,15,10,0,12,9,0,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c8420294a)] ?_
  decide +kernel

theorem step113667 : Forces 17 181 16 [1,3,0,10,15,12,9,0,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(702,p 0x2185062c6b146572d07128308414420834618830c2),(175,p 0x85b318b18c51754941c420c2c518828c2),(176,p 0x318c264210)] ?_
  decide +kernel

theorem step144053 : Forces 17 181 17 [1,3,0,10,0,12,9,15,0,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144054 : Forces 17 181 17 [1,3,16,10,0,12,9,15,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step144055 : Forces 17 181 17 [1,3,0,10,16,12,9,15,0,14,8,0,0,6,5,2] [] Required := by
  refine priced 9998 [(714,p 0x430a0c58d628c96940b49c4a4c34618830c2),(143,p 0x216cc62c63145ca4a04a4e2c518828c2),(143,p 0x18c6094a418c6)] ?_
  decide +kernel

theorem step166794 : Forces 17 181 18 [1,3,0,10,0,12,9,15,16,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c58d6286312318826394834618830c2),(4,p 0x2185062c6b14318922394834618830c2),(12,p 0x2184e62c6b14318922394834518828c2),(8,p 0x10b66316318a1e294824418820c2),(4,p 0x1b64c62c314a1c318818c2),(2,p 0x6cc630294a1c318818c2)] ?_
  decide +kernel

theorem step166795 : Forces 17 181 18 [1,3,17,10,0,12,9,15,16,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 30 ?_
  decide +kernel

theorem step166796 : Forces 17 181 18 [1,3,0,10,17,12,9,15,16,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step175631 : Forces 17 181 19 [1,3,0,10,0,12,9,15,16,14,8,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa26394834618830c2),(4,p 0x8506b0835635aa22394834618830c2),(12,p 0x8506b0735635aa22394834518828c2),(8,p 0x2135ac1e294824418820c2),(4,p 0xd6b4314a1c318818c2),(2,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step175632 : Forces 17 181 19 [1,3,18,10,0,12,9,15,16,14,8,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step175633 : Forces 17 181 19 [1,3,0,10,18,12,9,15,16,14,8,17,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175634 : Forces 17 181 19 [1,3,0,10,0,12,9,15,16,14,8,17,18,6,5,2] [] Required := by
  refine collision 7 9 12 16 31 ?_
  decide +kernel

theorem step166797 : Forces 17 181 18 [1,3,0,10,0,12,9,15,16,14,8,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step175631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175632⟩, True.intro⟩, step175633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166798 : Forces 17 181 18 [1,3,0,10,0,12,9,15,16,14,8,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 16 30 ?_
  decide +kernel

theorem step144056 : Forces 17 181 17 [1,3,0,10,0,12,9,15,16,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step166794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166795⟩, True.intro⟩, step166796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166797⟩, step166798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144057 : Forces 17 181 17 [1,3,0,10,0,12,9,15,0,14,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144058 : Forces 17 181 17 [1,3,0,10,0,12,9,15,0,14,8,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113668 : Forces 17 181 16 [1,3,0,10,0,12,9,15,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144054⟩, True.intro⟩, step144055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144056⟩, True.intro⟩, True.intro⟩, step144057⟩, step144058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144059 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144060 : Forces 17 181 17 [1,3,16,10,0,12,9,0,15,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step144061 : Forces 17 181 17 [1,3,0,10,16,12,9,0,15,14,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 37 ?_
  decide +kernel

theorem step144062 : Forces 17 181 17 [1,3,0,10,0,12,9,16,15,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 37 ?_
  decide +kernel

theorem step166799 : Forces 17 181 18 [1,3,0,10,0,12,9,0,15,14,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166800 : Forces 17 181 18 [1,3,17,10,0,12,9,0,15,14,8,16,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step166801 : Forces 17 181 18 [1,3,0,10,17,12,9,0,15,14,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step166802 : Forces 17 181 18 [1,3,0,10,0,12,9,17,15,14,8,16,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step166803 : Forces 17 181 18 [1,3,0,10,0,12,9,0,15,14,8,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step144063 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,14,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step166799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166800⟩, True.intro⟩, step166801⟩, True.intro⟩, True.intro⟩, step166802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144064 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,14,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 16 29 ?_
  decide +kernel

theorem step113669 : Forces 17 181 16 [1,3,0,10,0,12,9,0,15,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144060⟩, True.intro⟩, step144061⟩, True.intro⟩, True.intro⟩, step144062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144063⟩, step144064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144065 : Forces 17 181 17 [1,3,0,10,0,12,9,0,0,14,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8cb25a0e290626394834618830c2),(4,p 0x2141ac20d58d6a8cae5a0e290622394834618830c2),(12,p 0x2141ac1cd58d6a8cae520e250622394834518828c2),(8,p 0x84d6b0baa4a0e21061e294824418820c2),(4,p 0x1ad69544841c314a1c318818c2),(2,p 0x6b5a4c8420294a1c318818c2)] ?_
  decide +kernel

theorem step144066 : Forces 17 181 17 [1,3,16,10,0,12,9,0,0,14,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a4c8420294a)] ?_
  decide +kernel

theorem step144067 : Forces 17 181 17 [1,3,0,10,16,12,9,0,0,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step144068 : Forces 17 181 17 [1,3,0,10,0,12,9,16,0,14,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 37 ?_
  decide +kernel

theorem step166804 : Forces 17 181 18 [1,3,0,10,0,12,9,0,16,14,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166805 : Forces 17 181 18 [1,3,17,10,0,12,9,0,16,14,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 8 10 30 ?_
  decide +kernel

theorem step166806 : Forces 17 181 18 [1,3,0,10,17,12,9,0,16,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 38 ?_
  decide +kernel

theorem step166807 : Forces 17 181 18 [1,3,0,10,0,12,9,17,16,14,8,15,0,6,5,2] [] Required := by
  refine collision 5 8 8 11 38 ?_
  decide +kernel

theorem step166808 : Forces 17 181 18 [1,3,0,10,0,12,9,0,16,14,8,15,17,6,5,2] [] Required := by
  refine collision 8 10 12 16 30 ?_
  decide +kernel

theorem step144069 : Forces 17 181 17 [1,3,0,10,0,12,9,0,16,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step166804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166805⟩, True.intro⟩, step166806⟩, True.intro⟩, True.intro⟩, step166807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144070 : Forces 17 181 17 [1,3,0,10,0,12,9,0,0,14,8,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113670 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144066⟩, True.intro⟩, step144067⟩, True.intro⟩, True.intro⟩, step144068⟩, step144069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113671 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,14,8,0,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90383 : Forces 17 181 15 [1,3,0,10,0,12,9,0,0,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113666⟩, True.intro⟩, step113667⟩, True.intro⟩, True.intro⟩, step113668⟩, step113669⟩, True.intro⟩, True.intro⟩, step113670⟩, step113671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113672 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36cb25a0e290626394834618830c2),(4,p 0x42835841ab36cae5a0e290622394834618830c2),(12,p 0x42835839ab36cae520e250622394834518828c2),(8,p 0x2135ac32baa4a0e21061e294824418820c2),(4,p 0x6b5a5d544841c314a1c318818c2),(2,p 0x1ad6954c8420294a1c318818c2)] ?_
  decide +kernel

theorem step113673 : Forces 17 181 16 [1,3,15,10,0,12,9,0,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1ad6954c8420294a)] ?_
  decide +kernel

theorem step113674 : Forces 17 181 16 [1,3,0,10,15,12,9,0,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(256,p 0x2141ac20d59b6592d0714830941442083c718838c2),(513,p 0x10a0d6106acdb2b96838a418420a34618830c2)] ?_
  decide +kernel

theorem step113675 : Forces 17 181 16 [1,3,0,10,0,12,9,15,0,0,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(377,p 0x2141ac20d59b64b4a05a4e252622414834618830c2),(378,p 0x2141ac20d59964b4a0524e252622394834518828c2),(566,p 0x6b5a5c94a4294a1c318818c2),(1321,p 0x2a4a52)] ?_
  decide +kernel

theorem step144071 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step144072 : Forces 17 181 17 [1,3,16,10,0,12,9,0,15,0,8,14,0,6,5,2] [] Required := by
  refine priced 10001 [(357,p 0x10a0d6106acd98a49729071283111ca40c51862883142),(1072,p 0x84d6b0b96a49321071a2948),(2142,p 0x14a508420294a)] ?_
  decide +kernel

theorem step144073 : Forces 17 181 17 [1,3,0,10,16,12,9,0,15,0,8,14,0,6,5,2] [] Required := by
  refine priced 10006 [(194,p 0x10a0d6106ad09aa4992d0716830941442083c718838c2),(389,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(97,p 0x8506b083566cc524b948389418420a34618830c2),(97,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step166809 : Forces 17 181 18 [1,3,0,10,0,12,9,16,15,0,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a48c5205a8e294626394834618830c2),(4,p 0x10a0d6106acd98a48b5205a8e294622394834618830c2),(12,p 0x8506b073566cc5245a90294722394834518828c2),(8,p 0x2135ac325a9229481e294824418820c2),(4,p 0x6b5a5ca524314a1c318818c2),(2,p 0x1ad68a528294a1c318818c2)] ?_
  decide +kernel

theorem step166810 : Forces 17 181 18 [1,3,17,10,0,12,9,16,15,0,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 7 9 31 ?_
  decide +kernel

theorem step166811 : Forces 17 181 18 [1,3,0,10,17,12,9,16,15,0,8,14,0,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x2141ac20d59b314918a40b51c528c3c618830c2)] ?_
  decide +kernel

theorem step166812 : Forces 17 181 18 [1,3,0,10,0,12,9,16,15,17,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step166813 : Forces 17 181 18 [1,3,0,10,0,12,9,16,15,0,8,14,17,6,5,2] [] Required := by
  refine collision 5 8 11 14 37 ?_
  decide +kernel

theorem step144074 : Forces 17 181 17 [1,3,0,10,0,12,9,16,15,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166810⟩, True.intro⟩, step166811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166812⟩, True.intro⟩, True.intro⟩, step166813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166814 : Forces 17 181 18 [1,3,0,10,0,12,9,0,15,16,8,14,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step166815 : Forces 17 181 18 [1,3,17,10,0,12,9,0,15,16,8,14,0,6,5,2] [] Required := by
  refine collision 0 4 8 10 31 ?_
  decide +kernel

theorem step166816 : Forces 17 181 18 [1,3,0,10,17,12,9,0,15,16,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step166817 : Forces 17 181 18 [1,3,0,10,0,12,9,17,15,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 38 ?_
  decide +kernel

theorem step166818 : Forces 17 181 18 [1,3,0,10,0,12,9,0,15,16,8,14,17,6,5,2] [] Required := by
  refine collision 8 10 11 13 31 ?_
  decide +kernel

theorem step144075 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,16,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step166814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166815⟩, True.intro⟩, step166816⟩, True.intro⟩, True.intro⟩, step166817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144076 : Forces 17 181 17 [1,3,0,10,0,12,9,0,15,0,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113676 : Forces 17 181 16 [1,3,0,10,0,12,9,0,15,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144072⟩, True.intro⟩, step144073⟩, True.intro⟩, True.intro⟩, step144074⟩, True.intro⟩, step144075⟩, True.intro⟩, True.intro⟩, step144076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113677 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,15,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8cae5a0e250622394834618830c2),(370,p 0x6b5a4c8420294a1c318818c2),(1482,p 0x264210)] ?_
  decide +kernel

theorem step113678 : Forces 17 181 16 [1,3,0,10,0,12,9,0,0,0,8,14,15,6,5,2] [] Required := by
  refine collision 5 7 12 14 21 ?_
  decide +kernel

theorem step90384 : Forces 17 181 15 [1,3,0,10,0,12,9,0,0,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113673⟩, True.intro⟩, step113674⟩, True.intro⟩, True.intro⟩, step113675⟩, step113676⟩, step113677⟩, True.intro⟩, True.intro⟩, step113678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90385 : Forces 17 181 15 [1,3,0,10,0,12,9,0,0,0,8,0,14,6,5,2] [] Required := by
  refine priced 10000 [(526,p 0x21398b32baa4a0e21061e31482c418820c2),(1053,p 0x1d358b2eba64a0e21061e314824418820c2),(1579,p 0x5494a4294a)] ?_
  decide +kernel

theorem step71676 : Forces 17 181 14 [1,3,0,10,0,12,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90379⟩, True.intro⟩, step90380⟩, True.intro⟩, True.intro⟩, step90381⟩, step90382⟩, step90383⟩, True.intro⟩, step90384⟩, step90385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53597 : Forces 17 181 13 [1,3,0,10,0,12,9,0,0,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71676
  decide +kernel

end Pure17L181

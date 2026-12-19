import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step75218 : Forces 17 181 15 [1,3,0,0,0,12,7,0,10,0,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41c520c4cf34618830c2),(4,p 0x861418b3662925cb41c520c44f34618830c2),(12,p 0x861398b3662925ca41c4a0c44f34518828c2),(8,p 0x85b318b325a9254941c420c3cb24418820c2),(4,p 0x36c98c597294922420e3491c318818c2),(2,p 0xd98c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step75219 : Forces 17 181 15 [1,3,14,0,0,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x6cc63052942108162108)] ?_
  decide +kernel

theorem step94234 : Forces 17 181 16 [1,3,0,14,0,12,7,0,10,0,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94235 : Forces 17 181 16 [1,3,15,14,0,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step94236 : Forces 17 181 16 [1,3,0,14,15,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(417,p 0x2185062ce98a4972d0714830941442083c718838c2),(416,p 0x10c2731664c524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step94237 : Forces 17 181 16 [1,3,0,14,0,12,7,15,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x10c2731664c5245a9029472239482c518828c2),(278,p 0x85b318b325a9229481e294824418820c2),(278,p 0xdb263165ca524314a1c318818c2)] ?_
  decide +kernel

theorem step118916 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,15,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step118917 : Forces 17 181 17 [1,3,16,14,0,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step149508 : Forces 17 181 18 [1,3,0,14,16,12,7,0,10,15,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149509 : Forces 17 181 18 [1,3,17,14,16,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 1 4 8 11 34 ?_
  decide +kernel

theorem step149510 : Forces 17 181 18 [1,3,0,14,16,12,7,17,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step170234 : Forces 17 181 19 [1,3,0,14,16,12,7,0,10,15,9,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170235 : Forces 17 181 19 [1,3,18,14,16,12,7,0,10,15,9,17,0,5,6,2] [] Required := by
  refine collision 1 5 8 12 51 ?_
  decide +kernel

theorem step170236 : Forces 17 181 19 [1,3,0,14,16,12,7,18,10,15,9,17,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step170237 : Forces 17 181 19 [1,3,0,14,16,12,7,0,10,15,9,17,18,5,6,2] [] Required := by
  refine collision 4 7 11 13 35 ?_
  decide +kernel

theorem step149511 : Forces 17 181 18 [1,3,0,14,16,12,7,0,10,15,9,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149512 : Forces 17 181 18 [1,3,0,14,16,12,7,0,10,15,9,0,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step118918 : Forces 17 181 17 [1,3,0,14,16,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149511⟩, step149512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118919 : Forces 17 181 17 [1,3,0,14,0,12,7,16,10,15,9,0,0,5,6,2] [] Required := by
  refine priced 10000 [(667,p 0x2184e62c631431892239482c518828c2),(666,p 0x10b66316318a1e314824418820c2)] ?_
  decide +kernel

theorem step118920 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,15,9,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step118921 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,15,9,0,16,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x3e6b16318a2a4a0e21061e314824418820c2),(1,p 0xc98c59321071a29481c318818c2)] ?_
  decide +kernel

theorem step94238 : Forces 17 181 16 [1,3,0,14,0,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118917⟩, True.intro⟩, step118918⟩, True.intro⟩, True.intro⟩, step118919⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118920⟩, step118921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118922 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,0,9,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step118923 : Forces 17 181 17 [1,3,16,14,0,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step118924 : Forces 17 181 17 [1,3,0,14,16,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine priced 40 [(2,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(1,p 0x8506b0835664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118925 : Forces 17 181 17 [1,3,0,14,0,12,7,16,10,0,9,15,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0735664c5245a9029472239482c518828c2),(477,p 0x6b5a5ca524294a1c318818c2)] ?_
  decide +kernel

theorem step149513 : Forces 17 181 18 [1,3,0,14,0,12,7,0,10,16,9,15,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step149514 : Forces 17 181 18 [1,3,17,14,0,12,7,0,10,16,9,15,0,5,6,2] [] Required := by
  refine collision 0 4 8 11 35 ?_
  decide +kernel

theorem step149515 : Forces 17 181 18 [1,3,0,14,17,12,7,0,10,16,9,15,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149516 : Forces 17 181 18 [1,3,0,14,0,12,7,17,10,16,9,15,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step149517 : Forces 17 181 18 [1,3,0,14,0,12,7,0,10,16,9,15,17,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step118926 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,16,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step149513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149514⟩, True.intro⟩, step149515⟩, True.intro⟩, True.intro⟩, step149516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118927 : Forces 17 181 17 [1,3,0,14,0,12,7,0,10,0,9,15,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94239 : Forces 17 181 16 [1,3,0,14,0,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step118922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118923⟩, True.intro⟩, step118924⟩, True.intro⟩, True.intro⟩, step118925⟩, True.intro⟩, step118926⟩, True.intro⟩, True.intro⟩, step118927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94240 : Forces 17 181 16 [1,3,0,14,0,12,7,0,10,0,9,0,15,5,6,2] [] Required := by
  refine priced 10002 [(833,p 0x109cc5992d492a4a0e25061e314824418820c2),(834,p 0xd98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step75220 : Forces 17 181 15 [1,3,0,14,0,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94235⟩, True.intro⟩, step94236⟩, True.intro⟩, True.intro⟩, step94237⟩, True.intro⟩, step94238⟩, True.intro⟩, step94239⟩, step94240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94241 : Forces 17 181 16 [1,3,0,0,14,12,7,0,10,0,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step94242 : Forces 17 181 16 [1,3,15,0,14,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step94243 : Forces 17 181 16 [1,3,0,15,14,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(417,p 0x2185062ce98a4972d0714830941442083c718838c2),(416,p 0x10c2731664c524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step94244 : Forces 17 181 16 [1,3,0,0,14,12,7,15,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 9998 [(333,p 0x861418b3262922d4816a38f34518828c2),(167,p 0x861398b3262922d4816a38f34518828c2),(333,p 0x861398b3262922d4816a38f2c518828c2),(167,p 0x2164c62cb96a48b24418820c2),(333,p 0x1b64c62cb94a4891c318818c2)] ?_
  decide +kernel

theorem step118928 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,15,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step118929 : Forces 17 181 17 [1,3,16,0,14,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step149518 : Forces 17 181 18 [1,3,0,16,14,12,7,0,10,15,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149519 : Forces 17 181 18 [1,3,17,16,14,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 4 7 33 ?_
  decide +kernel

theorem step149520 : Forces 17 181 18 [1,3,0,16,14,12,7,17,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step149521 : Forces 17 181 18 [1,3,0,16,14,12,7,0,10,15,9,17,0,5,6,2] [] Required := by
  refine collision 4 6 10 12 26 ?_
  decide +kernel

theorem step149522 : Forces 17 181 18 [1,3,0,16,14,12,7,0,10,15,9,0,17,5,6,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step118930 : Forces 17 181 17 [1,3,0,16,14,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149521⟩, step149522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118931 : Forces 17 181 17 [1,3,0,0,14,12,7,16,10,15,9,0,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step118932 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,15,9,16,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step118933 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,15,9,0,16,5,6,2] [] Required := by
  refine priced 4998 [(185,p 0x85062c83143989325a0e2d061482933c718838c2),(93,p 0x64c62c992838b1c318818c2),(648,p 0x64c62c89083891c318818c2)] ?_
  decide +kernel

theorem step94245 : Forces 17 181 16 [1,3,0,0,14,12,7,0,10,15,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118929⟩, step118930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118932⟩, step118933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118934 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,0,9,15,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step118935 : Forces 17 181 17 [1,3,16,0,14,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step118936 : Forces 17 181 17 [1,3,0,16,14,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine priced 40 [(2,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(1,p 0x8506b0835664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118937 : Forces 17 181 17 [1,3,0,0,14,12,7,16,10,0,9,15,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step118938 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,16,9,15,0,5,6,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step118939 : Forces 17 181 17 [1,3,0,0,14,12,7,0,10,0,9,15,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290612828f34618830c2),(4,p 0x1b31492e5a0e290610828f34618830c2),(12,p 0x1b31492e520e250610828f34518828c2),(8,p 0xc96a495250710830b24418820c2),(4,p 0x5ca52489083891c318818c2),(2,p 0x294a1084091c318818c2)] ?_
  decide +kernel

theorem step94246 : Forces 17 181 16 [1,3,0,0,14,12,7,0,10,0,9,15,0,5,6,2] [] Required := by
  refine splitGap ?_ step118934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118935⟩, step118936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118937⟩, True.intro⟩, step118938⟩, True.intro⟩, True.intro⟩, step118939⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94247 : Forces 17 181 16 [1,3,0,0,14,12,7,0,10,0,9,0,15,5,6,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step75221 : Forces 17 181 15 [1,3,0,0,14,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94242⟩, step94243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94244⟩, True.intro⟩, step94245⟩, True.intro⟩, step94246⟩, step94247⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75222 : Forces 17 181 15 [1,3,0,0,0,12,7,14,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 10002 [(360,p 0x430a0c59b314918a40b51c528c4d134618830c2),(181,p 0x430a0c599314916a40b51c528c4cf2c518828c2),(180,p 0x10ba631664b52452903cd24418820c2),(270,p 0x10b6631664b52452903cb24418820c2),(90,p 0x85b318b2e5a923cb24418820c2),(270,p 0x1b64c62c52942c91c318818c2)] ?_
  decide +kernel

theorem step94248 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,14,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step94249 : Forces 17 181 16 [1,3,15,0,0,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118940 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,14,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step118941 : Forces 17 181 17 [1,3,16,15,0,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step149523 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,14,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149524 : Forces 17 181 18 [1,3,17,15,16,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 35 ?_
  decide +kernel

theorem step149525 : Forces 17 181 18 [1,3,0,15,16,12,7,17,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149526 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,14,9,17,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149527 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,14,9,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step118942 : Forces 17 181 17 [1,3,0,15,16,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149526⟩, step149527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118943 : Forces 17 181 17 [1,3,0,15,0,12,7,16,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step118944 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,14,9,16,0,5,6,2] [] Required := by
  refine priced 5002 [(230,p 0x10a0d6106ac835439a932620e2d062641483c718838c2),(115,p 0x2135ac2a4a0e21061e294824418820c2),(115,p 0x6b5a44841c314a1c318818c2),(172,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step118945 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,14,9,0,16,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x3e6b16318a2a4a0e21061e314824418820c2),(1,p 0xc98c59321071a29481c318818c2)] ?_
  decide +kernel

theorem step94250 : Forces 17 181 16 [1,3,0,15,0,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118941⟩, True.intro⟩, step118942⟩, True.intro⟩, True.intro⟩, step118943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118944⟩, step118945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118946 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,14,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step118947 : Forces 17 181 17 [1,3,16,0,15,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step149528 : Forces 17 181 18 [1,3,0,16,15,12,7,0,10,14,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149529 : Forces 17 181 18 [1,3,17,16,15,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step149530 : Forces 17 181 18 [1,3,0,16,15,12,7,17,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step149531 : Forces 17 181 18 [1,3,0,16,15,12,7,0,10,14,9,17,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149532 : Forces 17 181 18 [1,3,0,16,15,12,7,0,10,14,9,0,17,5,6,2] [] Required := by
  refine priced 9998 [(526,p 0x21418b1ac50c624b968389418420a2c518828c2),(527,p 0x19318b264a0e24318818c2),(1052,p 0x19318b22420e1c318818c2)] ?_
  decide +kernel

theorem step118948 : Forces 17 181 17 [1,3,0,16,15,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149529⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149530⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149531⟩, step149532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118949 : Forces 17 181 17 [1,3,0,0,15,12,7,16,10,14,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step118950 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,14,9,16,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step118951 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,14,9,0,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step94251 : Forces 17 181 16 [1,3,0,0,15,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118947⟩, step118948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118950⟩, step118951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94252 : Forces 17 181 16 [1,3,0,0,0,12,7,15,10,14,9,0,0,5,6,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac50c62463104cf34618830c2),(555,p 0x216cc62c63143cb24418820c2)] ?_
  decide +kernel

theorem step94253 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,14,9,15,0,5,6,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step94254 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,14,9,0,15,5,6,2] [] Required := by
  refine priced 9999 [(392,p 0x10a0c58e62863125cb41c520c4cf2c518828c2),(196,p 0x3663164c941c420c3cb1c318818c2),(1961,p 0x19318b22420e3491c318818c2),(980,p 0x162108)] ?_
  decide +kernel

theorem step75223 : Forces 17 181 15 [1,3,0,0,0,12,7,0,10,14,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94249⟩, step94250⟩, step94251⟩, True.intro⟩, True.intro⟩, step94252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94253⟩, step94254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94255 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,0,9,14,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step94256 : Forces 17 181 16 [1,3,15,0,0,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118952 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,0,9,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step118953 : Forces 17 181 17 [1,3,16,15,0,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step149533 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,0,9,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step149534 : Forces 17 181 18 [1,3,17,15,16,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 35 ?_
  decide +kernel

theorem step149535 : Forces 17 181 18 [1,3,0,15,16,12,7,17,10,0,9,14,0,5,6,2] [] Required := by
  refine priced 9997 [(588,p 0x2141ac20d59b314918a40b51c528c34618830c2),(196,p 0x10a0d6106acc98a48b520528e2c518828c2),(589,p 0xa52818c6)] ?_
  decide +kernel

theorem step149536 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,17,9,14,0,5,6,2] [] Required := by
  refine collision 3 7 8 12 50 ?_
  decide +kernel

theorem step149537 : Forces 17 181 18 [1,3,0,15,16,12,7,0,10,0,9,14,17,5,6,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step118954 : Forces 17 181 17 [1,3,0,15,16,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149535⟩, True.intro⟩, step149536⟩, True.intro⟩, True.intro⟩, step149537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118955 : Forces 17 181 17 [1,3,0,15,0,12,7,16,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step149538 : Forces 17 181 18 [1,3,0,15,0,12,7,0,10,16,9,14,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step149539 : Forces 17 181 18 [1,3,17,15,0,12,7,0,10,16,9,14,0,5,6,2] [] Required := by
  refine collision 1 4 8 11 35 ?_
  decide +kernel

theorem step170238 : Forces 17 181 19 [1,3,0,15,17,12,7,0,10,16,9,14,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170239 : Forces 17 181 19 [1,3,18,15,17,12,7,0,10,16,9,14,0,5,6,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step170240 : Forces 17 181 19 [1,3,0,15,17,12,7,18,10,16,9,14,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step170241 : Forces 17 181 19 [1,3,0,15,17,12,7,0,10,16,9,14,18,5,6,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step149540 : Forces 17 181 18 [1,3,0,15,17,12,7,0,10,16,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step170238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170239⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149541 : Forces 17 181 18 [1,3,0,15,0,12,7,17,10,16,9,14,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a92641483c718838c2),(769,p 0xd6b4294a1c318818c2)] ?_
  decide +kernel

theorem step149542 : Forces 17 181 18 [1,3,0,15,0,12,7,0,10,16,9,14,17,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step118956 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,16,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step149538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149539⟩, True.intro⟩, step149540⟩, True.intro⟩, True.intro⟩, step149541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118957 : Forces 17 181 17 [1,3,0,15,0,12,7,0,10,0,9,14,16,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x1b3149325a0e290626394834618830c2),(4,p 0x1b31492e5a0e290622394834618830c2),(12,p 0x1b31492e520e250622394834518828c2),(8,p 0x192d492a4a0e21061e294824418820c2),(4,p 0x2e529244841c314a1c318818c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step94257 : Forces 17 181 16 [1,3,0,15,0,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step118952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118953⟩, True.intro⟩, step118954⟩, True.intro⟩, True.intro⟩, step118955⟩, True.intro⟩, step118956⟩, True.intro⟩, True.intro⟩, step118957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118958 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,0,9,14,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step118959 : Forces 17 181 17 [1,3,16,0,15,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step118960 : Forces 17 181 17 [1,3,0,16,15,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine priced 40 [(2,p 0x10a0d6106ace98a4992d0714830941442083c718838c2),(1,p 0x8506b0835664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118961 : Forces 17 181 17 [1,3,0,0,15,12,7,16,10,0,9,14,0,5,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step118962 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,16,9,14,0,5,6,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0d6106ac835439a932620e2d061482913c718838c2),(769,p 0x35ad1084091c318818c2)] ?_
  decide +kernel

theorem step118963 : Forces 17 181 17 [1,3,0,0,15,12,7,0,10,0,9,14,16,5,6,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step94258 : Forces 17 181 16 [1,3,0,0,15,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step118958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118959⟩, step118960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118961⟩, True.intro⟩, step118962⟩, True.intro⟩, True.intro⟩, step118963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94259 : Forces 17 181 16 [1,3,0,0,0,12,7,15,10,0,9,14,0,5,6,2] [] Required := by
  refine priced 9999 [(476,p 0x2141ac20d59b314918a40b51c528c4cf34618830c2),(238,p 0x10a0d6106acd98a48b5205a8e44f2c518828c2),(238,p 0x35ad2e52923491c318818c2),(477,p 0xd6b452942c91c318818c2)] ?_
  decide +kernel

theorem step94260 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,15,9,14,0,5,6,2] [] Required := by
  refine priced 5002 [(230,p 0x2141ac20d5906a8735264c41c5a0c4d13c718838c2),(115,p 0x426b5854941c420c3cb24418820c2),(115,p 0x35ad22420e3491c318818c2),(172,p 0xd6b442102c91c318818c2)] ?_
  decide +kernel

theorem step94261 : Forces 17 181 16 [1,3,0,0,0,12,7,0,10,0,9,14,15,5,6,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step75224 : Forces 17 181 15 [1,3,0,0,0,12,7,0,10,0,9,14,0,5,6,2] [] Required := by
  refine splitGap ?_ step94255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94256⟩, step94257⟩, step94258⟩, True.intro⟩, True.intro⟩, step94259⟩, True.intro⟩, step94260⟩, True.intro⟩, True.intro⟩, step94261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75225 : Forces 17 181 15 [1,3,0,0,0,12,7,0,10,0,9,0,14,5,6,2] [] Required := by
  refine collision 5 7 12 14 19 ?_
  decide +kernel

theorem step58546 : Forces 17 181 14 [1,3,0,0,0,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75219⟩, step75220⟩, step75221⟩, True.intro⟩, True.intro⟩, step75222⟩, True.intro⟩, step75223⟩, True.intro⟩, step75224⟩, step75225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34942 : Forces 17 181 13 [1,3,0,0,0,12,7,0,10,0,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58546
  decide +kernel

theorem step34943 : Forces 17 181 13 [1,3,0,0,0,0,7,12,10,0,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x861398b3262922d4816a39344f2c518828c2),(477,p 0x1b318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step75226 : Forces 17 181 15 [1,3,0,0,0,0,7,0,10,12,9,0,0,5,6,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step75227 : Forces 17 181 15 [1,3,14,0,0,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step94262 : Forces 17 181 16 [1,3,0,14,0,0,7,0,10,12,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step94263 : Forces 17 181 16 [1,3,15,14,0,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x2164c62c63144c941c79e2948)] ?_
  decide +kernel

theorem step118964 : Forces 17 181 17 [1,3,0,14,15,0,7,0,10,12,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118965 : Forces 17 181 17 [1,3,16,14,15,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0xd98c608420318c)] ?_
  decide +kernel

theorem step118966 : Forces 17 181 17 [1,3,0,14,15,16,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step118967 : Forces 17 181 17 [1,3,0,14,15,0,7,16,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118968 : Forces 17 181 17 [1,3,0,14,15,0,7,0,10,12,9,16,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x42835839ab2e5a0e4c831439882c518828c2),(1,p 0x42835839ab2e520e4c731439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step118969 : Forces 17 181 17 [1,3,0,14,15,0,7,0,10,12,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step94264 : Forces 17 181 16 [1,3,0,14,15,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118965⟩, True.intro⟩, True.intro⟩, step118966⟩, True.intro⟩, step118967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118968⟩, step118969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94265 : Forces 17 181 16 [1,3,0,14,0,15,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step94266 : Forces 17 181 16 [1,3,0,14,0,0,7,15,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step94267 : Forces 17 181 16 [1,3,0,14,0,0,7,0,10,12,9,15,0,5,6,2] [] Required := by
  refine priced 9999 [(256,p 0x2141ac20d5906a8735264c41cba641483c718838c2),(257,p 0x8506b073565ca41c99e39482c518828c2),(513,p 0x426b5854941c89e294824418820c2),(256,p 0x6b5a21081e294a1c318818c2)] ?_
  decide +kernel

theorem step94268 : Forces 17 181 16 [1,3,0,14,0,0,7,0,10,12,9,0,15,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x10a0c58e62863125cb41c9a239482c518828c2),(5,p 0x631844841c79629481c318818c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step75228 : Forces 17 181 15 [1,3,0,14,0,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94263⟩, True.intro⟩, step94264⟩, step94265⟩, True.intro⟩, step94266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94267⟩, step94268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94269 : Forces 17 181 16 [1,3,0,0,14,0,7,0,10,12,9,0,0,5,6,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step94270 : Forces 17 181 16 [1,3,15,0,14,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x10b66316318a264a0e3c731458841842082102),(833,p 0x759318b26420e3c63142108),(833,p 0x318c1084063182108)] ?_
  decide +kernel

theorem step118970 : Forces 17 181 17 [1,3,0,15,14,0,7,0,10,12,9,0,0,5,6,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step118971 : Forces 17 181 17 [1,3,16,15,14,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step149543 : Forces 17 181 18 [1,3,0,15,14,16,7,0,10,12,9,0,0,5,6,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step149544 : Forces 17 181 18 [1,3,17,15,14,16,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 11 21 ?_
  decide +kernel

theorem step149545 : Forces 17 181 18 [1,3,0,15,14,16,7,17,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc58c62863122c518828c2),(278,p 0x216cc62c631424418820c2),(278,p 0xdb263161c318818c2)] ?_
  decide +kernel

theorem step170242 : Forces 17 181 19 [1,3,0,15,14,16,7,0,10,12,9,17,0,5,6,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step170243 : Forces 17 181 19 [1,3,18,15,14,16,7,0,10,12,9,17,0,5,6,2] [] Required := by
  refine collision 1 3 9 11 21 ?_
  decide +kernel

theorem step170244 : Forces 17 181 19 [1,3,0,15,14,16,7,18,10,12,9,17,0,5,6,2] [] Required := by
  refine priced 17 [(1,p 0x2141ac20d5906a86b523c718838c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step170245 : Forces 17 181 19 [1,3,0,15,14,16,7,0,10,12,9,17,18,5,6,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step149546 : Forces 17 181 18 [1,3,0,15,14,16,7,0,10,12,9,17,0,5,6,2] [] Required := by
  refine splitGap ?_ step170242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149547 : Forces 17 181 18 [1,3,0,15,14,16,7,0,10,12,9,0,17,5,6,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step118972 : Forces 17 181 17 [1,3,0,15,14,16,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step149543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149546⟩, step149547⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118973 : Forces 17 181 17 [1,3,0,15,14,0,7,16,10,12,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc58c62863124c831439882c518828c2),(477,p 0x6cc630398c1c318818c2)] ?_
  decide +kernel

theorem step118974 : Forces 17 181 17 [1,3,0,15,14,0,7,0,10,12,9,16,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x42835839ab2e5a0e4c831439882c518828c2),(1,p 0x42835839ab2e520e4c731439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step118975 : Forces 17 181 17 [1,3,0,15,14,0,7,0,10,12,9,0,16,5,6,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step94271 : Forces 17 181 16 [1,3,0,15,14,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step118970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118971⟩, True.intro⟩, True.intro⟩, step118972⟩, True.intro⟩, step118973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118974⟩, step118975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94272 : Forces 17 181 16 [1,3,0,0,14,15,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step94273 : Forces 17 181 16 [1,3,0,0,14,0,7,15,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step94274 : Forces 17 181 16 [1,3,0,0,14,0,7,0,10,12,9,15,0,5,6,2] [] Required := by
  refine priced 10003 [(164,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(328,p 0x8506b073565cb41c990628f2c518828c2),(328,p 0x8506b073565ca41c98e628f2c518828c2),(491,p 0x6b5a21080e63091c318818c2),(164,p 0x18c61218c6)] ?_
  decide +kernel

theorem step94275 : Forces 17 181 16 [1,3,0,0,14,0,7,0,10,12,9,0,15,5,6,2] [] Required := by
  refine priced 9996 [(444,p 0x10a0c58e62863125cb41ca90628f2c518828c2),(889,p 0x3263164c841c78c628b1c318818c2),(889,p 0x32631644841c78c62891c318818c2),(222,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step75229 : Forces 17 181 15 [1,3,0,0,14,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step94269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94270⟩, step94271⟩, True.intro⟩, step94272⟩, True.intro⟩, step94273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step94274⟩, step94275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75230 : Forces 17 181 15 [1,3,0,0,0,14,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step75231 : Forces 17 181 15 [1,3,0,0,0,0,7,14,10,12,9,0,0,5,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step75232 : Forces 17 181 15 [1,3,0,0,0,0,7,0,10,12,9,14,0,5,6,2] [] Required := by
  refine priced 9996 [(179,p 0x42835841ab20d50e6a4c9883974d13c718838c2),(404,p 0x10a0d60e6acb96839344f2c518828c2),(224,p 0x10a0d60e6acb9483933cf2c518828c2),(493,p 0x35ad10840f2c91c318818c2),(180,p 0x1a59218c6)] ?_
  decide +kernel

theorem step75233 : Forces 17 181 15 [1,3,0,0,0,0,7,0,10,12,9,0,14,5,6,2] [] Required := by
  refine priced 10000 [(148,p 0x21418b20c50c624c9683954cf34618830c2),(51,p 0x21418b1ac50c624b96839544f34618830c2),(100,p 0x213d8b18c50c624b96839344f34518828c2),(244,p 0x21398b18c50c624b94839344f34518828c2),(99,p 0x21398b18c50c624b94839344f2c518828c2),(300,p 0xe98c58c628a9283913cd24418820c2),(191,p 0x64c62c990838f34b24318818c2),(4,p 0x64c62c990838f34b1c318818c2),(4,p 0x64c62c890838f34b1c318818c2),(144,p 0x64c62c890838f3491c318818c2),(78,p 0x318c10840d2c91c318818c2),(27,p 0x631821081a59218c6)] ?_
  decide +kernel

theorem step58547 : Forces 17 181 14 [1,3,0,0,0,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step75226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75227⟩, step75228⟩, step75229⟩, step75230⟩, True.intro⟩, step75231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75232⟩, step75233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34944 : Forces 17 181 13 [1,3,0,0,0,0,7,0,10,12,9,0,0,5,6,2] [] Required := by
  refine advance 13 16 ?_ step58547
  decide +kernel

theorem step34945 : Forces 17 181 13 [1,3,0,0,0,0,7,0,10,0,9,12,0,5,6,2] [] Required := by
  refine priced 9999 [(952,p 0x8506b0735664c524b94839344f2c518828c2),(477,p 0x1ad697294910840f2c91c318818c2),(476,p 0x318c)] ?_
  decide +kernel

theorem step34946 : Forces 17 181 13 [1,3,0,0,0,0,7,0,10,0,9,0,12,5,6,2] [] Required := by
  refine priced 10001 [(148,p 0x42831684c524c9683954cf34618830c2),(51,p 0x4283166cc524b96839544f34618830c2),(100,p 0x427b1664c524b96839344f34518828c2),(244,p 0x42731664c524b94839344f34518828c2),(99,p 0x42731664c524b94839344f2c518828c2),(300,p 0x3a631664b524a9283913cd24418820c2),(191,p 0x3263165ca524990838f34b24318818c2),(4,p 0x3263165ca524990838f34b1c318818c2),(4,p 0x3263165ca524890838f34b1c318818c2),(144,p 0x3263165ca524890838f3491c318818c2),(78,p 0x6318294a10840d2c91c318818c2),(27,p 0xc630529421081a59218c6)] ?_
  decide +kernel

end Pure17L181

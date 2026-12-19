import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90490 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step90491 : Forces 17 181 15 [1,3,14,12,0,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step113910 : Forces 17 181 16 [1,3,0,12,14,0,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step113911 : Forces 17 181 16 [1,3,15,12,14,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062d098a49931072e518a24c41061873083982),(46,p 0x2185062d098a49931072a498a20c40e61863083182),(2,p 0x2185062cf98a4992d072a498a20c40e61863083182),(78,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(321,p 0x861418b3262925ca41c99062873103186),(379,p 0x42f98c5992d492a4a0e4473143188),(81,p 0x216cc62cc96a495250722398a),(308,p 0x2164c62cb96a49521071e398a),(14,p 0x1b318c14a51121071e318a),(29,p 0x1b318c14a508420318c),(978,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step144407 : Forces 17 181 17 [1,3,0,12,14,15,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144408 : Forces 17 181 17 [1,3,16,12,14,15,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10c2831664c524b948389418420a),(967,p 0x85b318b325a9254941c420c),(323,p 0x42c98c5972d4926420e)] ?_
  decide +kernel

theorem step144409 : Forces 17 181 17 [1,3,0,12,14,15,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step144410 : Forces 17 181 17 [1,3,0,12,14,15,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144411 : Forces 17 181 17 [1,3,0,12,14,15,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144412 : Forces 17 181 17 [1,3,0,12,14,15,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113912 : Forces 17 181 16 [1,3,0,12,14,15,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144409⟩, True.intro⟩, step144410⟩, True.intro⟩, step144411⟩, step144412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113913 : Forces 17 181 16 [1,3,0,12,14,0,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(152,p 0x42c98c5972d491e318a24418820c2),(303,p 0x36c98c59729491e318a1c318818c2)] ?_
  decide +kernel

theorem step144413 : Forces 17 181 17 [1,3,0,12,14,0,9,0,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144414 : Forces 17 181 17 [1,3,16,12,14,0,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x10ba6316318a2a4a0e4473143188)] ?_
  decide +kernel

theorem step144415 : Forces 17 181 17 [1,3,0,12,14,16,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144416 : Forces 17 181 17 [1,3,0,12,14,0,9,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step144417 : Forces 17 181 17 [1,3,0,12,14,0,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step144418 : Forces 17 181 17 [1,3,0,12,14,0,9,0,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 10004 [(690,p 0x85062c6b1431892e520e4c8314398834518828c2),(517,p 0xc98c59321071e318a24418820c2)] ?_
  decide +kernel

theorem step113914 : Forces 17 181 16 [1,3,0,12,14,0,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144414⟩, True.intro⟩, True.intro⟩, step144415⟩, True.intro⟩, step144416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144417⟩, step144418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113915 : Forces 17 181 16 [1,3,0,12,14,0,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c731439882c518828c2),(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step113916 : Forces 17 181 16 [1,3,0,12,14,0,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90492 : Forces 17 181 15 [1,3,0,12,14,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113911⟩, True.intro⟩, True.intro⟩, step113912⟩, True.intro⟩, step113913⟩, True.intro⟩, step113914⟩, True.intro⟩, step113915⟩, step113916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113917 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step113918 : Forces 17 181 16 [1,3,15,12,0,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step144419 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144420 : Forces 17 181 17 [1,3,16,12,15,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10c2831664c524b948389418420a),(967,p 0x85b318b325a9254941c420c),(323,p 0x42c98c5972d4926420e)] ?_
  decide +kernel

theorem step167114 : Forces 17 181 18 [1,3,0,12,15,14,9,16,10,0,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x430a0c59b314918a40b51c528c34618830c2),(4,p 0x430a0c59b314916a40b51c528c34618830c2),(12,p 0x2184e62cd98a48b520528e34518828c2),(8,p 0x10b6631664b524529024418820c2),(4,p 0x6d9318b2e52921c318818c2),(2,p 0x6cc63052941c318818c2)] ?_
  decide +kernel

theorem step167115 : Forces 17 181 18 [1,3,17,12,15,14,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step167116 : Forces 17 181 18 [1,3,0,12,15,14,9,16,10,17,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step167117 : Forces 17 181 18 [1,3,0,12,15,14,9,16,10,0,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167118 : Forces 17 181 18 [1,3,0,12,15,14,9,16,10,0,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144421 : Forces 17 181 17 [1,3,0,12,15,14,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167116⟩, True.intro⟩, step167117⟩, step167118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167119 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,16,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167120 : Forces 17 181 18 [1,3,17,12,15,14,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step167121 : Forces 17 181 18 [1,3,0,12,15,14,9,17,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 26 ?_
  decide +kernel

theorem step167122 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,16,8,17,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167123 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,16,8,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144422 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167121⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167122⟩, step167123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167124 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167125 : Forces 17 181 18 [1,3,17,12,15,14,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step167126 : Forces 17 181 18 [1,3,0,12,15,14,9,17,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step167127 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167128 : Forces 17 181 18 [1,3,0,12,15,14,9,0,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144423 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167126⟩, True.intro⟩, step167127⟩, True.intro⟩, True.intro⟩, step167128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144424 : Forces 17 181 17 [1,3,0,12,15,14,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step113919 : Forces 17 181 16 [1,3,0,12,15,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144421⟩, True.intro⟩, step144422⟩, True.intro⟩, step144423⟩, step144424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144425 : Forces 17 181 17 [1,3,0,12,0,14,9,15,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062cd98a48c5205a8e294626394834618830c2),(4,p 0x2185062cd98a48b5205a8e294622394834618830c2),(12,p 0x10c273166cc5245a90294722394834518828c2),(8,p 0x85b318b325a9229481e294824418820c2),(4,p 0xdb263165ca524314a1c318818c2),(2,p 0xd98c60a528294a1c318818c2)] ?_
  decide +kernel

theorem step144426 : Forces 17 181 17 [1,3,16,12,0,14,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59729491a2948),(1,p 0x18c60a528294a)] ?_
  decide +kernel

theorem step144427 : Forces 17 181 17 [1,3,0,12,16,14,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2184e62cc98a48b520528e2c518828c2),(417,p 0x859318b2e5a9224418820c2),(833,p 0xc6305294)] ?_
  decide +kernel

theorem step144428 : Forces 17 181 17 [1,3,0,12,0,14,9,15,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step144429 : Forces 17 181 17 [1,3,0,12,0,14,9,15,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144430 : Forces 17 181 17 [1,3,0,12,0,14,9,15,10,0,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x42831664b5245a9029472239482c518828c2),(513,p 0xd98c5972d491e294824418820c2)] ?_
  decide +kernel

theorem step113920 : Forces 17 181 16 [1,3,0,12,0,14,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144426⟩, True.intro⟩, step144427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144428⟩, True.intro⟩, step144429⟩, step144430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113921 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113922 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113923 : Forces 17 181 16 [1,3,0,12,0,14,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c59b31492e5a0e25062239482c518828c2),(953,p 0xe98c5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step90493 : Forces 17 181 15 [1,3,0,12,0,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113918⟩, True.intro⟩, step113919⟩, True.intro⟩, True.intro⟩, step113920⟩, True.intro⟩, step113921⟩, True.intro⟩, step113922⟩, step113923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90494 : Forces 17 181 15 [1,3,0,12,0,0,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(351,p 0x4309cc599314916a40b51c9a239482c518828c2),(526,p 0x4309cc599314916a40a51c9a239482c518828c2),(176,p 0x216cc62cc96a48a52089e294824418820c2),(175,p 0xeb263165cb52479a294824418820c2)] ?_
  decide +kernel

theorem step113924 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step113925 : Forces 17 181 16 [1,3,15,12,0,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step144431 : Forces 17 181 17 [1,3,0,12,15,0,9,0,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144432 : Forces 17 181 17 [1,3,16,12,15,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 32 ?_
  decide +kernel

theorem step167129 : Forces 17 181 18 [1,3,0,12,15,16,9,0,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167130 : Forces 17 181 18 [1,3,17,12,15,16,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 32 ?_
  decide +kernel

theorem step167131 : Forces 17 181 18 [1,3,0,12,15,16,9,17,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step167132 : Forces 17 181 18 [1,3,0,12,15,16,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167133 : Forces 17 181 18 [1,3,0,12,15,16,9,0,10,14,8,0,17,6,5,2] [] Required := by
  refine priced 9999 [(323,p 0x21418b1ac50c624b968389418420a34518828c2),(322,p 0x109cc58c62863125ca41c420c2c518828c2),(1290,p 0x19318b26420e1c318818c2)] ?_
  decide +kernel

theorem step144433 : Forces 17 181 17 [1,3,0,12,15,16,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167132⟩, step167133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144434 : Forces 17 181 17 [1,3,0,12,15,0,9,16,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144435 : Forces 17 181 17 [1,3,0,12,15,0,9,0,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144436 : Forces 17 181 17 [1,3,0,12,15,0,9,0,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step113926 : Forces 17 181 16 [1,3,0,12,15,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144432⟩, True.intro⟩, True.intro⟩, step144433⟩, True.intro⟩, step144434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144435⟩, step144436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113927 : Forces 17 181 16 [1,3,0,12,0,15,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step113928 : Forces 17 181 16 [1,3,0,12,0,0,9,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step113929 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b073565ca41c99e39482c518828c2),(1,p 0x421034529418c6)] ?_
  decide +kernel

theorem step113930 : Forces 17 181 16 [1,3,0,12,0,0,9,0,10,14,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step90495 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113925⟩, True.intro⟩, step113926⟩, step113927⟩, True.intro⟩, step113928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113929⟩, step113930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90496 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c99e39482c518828c2),(1,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step90497 : Forces 17 181 15 [1,3,0,12,0,0,9,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(192,p 0x21418b3662925cb41c9a2394834518828c2),(193,p 0x21418b3262925cb41c9a239482c518828c2),(192,p 0x21418b3262925ca41c99e39482c518828c2),(192,p 0x1b318b2e5a924c841c79a294824418820c2),(1154,p 0x19318b2e52924c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step71690 : Forces 17 181 14 [1,3,0,12,0,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90491⟩, True.intro⟩, step90492⟩, step90493⟩, True.intro⟩, step90494⟩, True.intro⟩, step90495⟩, True.intro⟩, step90496⟩, step90497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53632 : Forces 17 181 13 [1,3,0,12,0,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71690
  decide +kernel

theorem step90498 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90499 : Forces 17 181 15 [1,3,14,0,12,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step113931 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step113932 : Forces 17 181 16 [1,3,15,14,12,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step144437 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144438 : Forces 17 181 17 [1,3,16,14,12,15,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(323,p 0x10c2831664c524b948389418420a),(967,p 0x85b318b325a9254941c420c),(323,p 0x42c98c5972d4926420e)] ?_
  decide +kernel

theorem step144439 : Forces 17 181 17 [1,3,0,14,12,15,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step144440 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144441 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144442 : Forces 17 181 17 [1,3,0,14,12,15,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113933 : Forces 17 181 16 [1,3,0,14,12,15,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144439⟩, True.intro⟩, step144440⟩, True.intro⟩, step144441⟩, step144442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113934 : Forces 17 181 16 [1,3,0,14,12,0,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(152,p 0x42c98c5972d491e318a24418820c2),(303,p 0x36c98c59729491e318a1c318818c2)] ?_
  decide +kernel

theorem step144443 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144444 : Forces 17 181 17 [1,3,16,14,12,0,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step144445 : Forces 17 181 17 [1,3,0,14,12,16,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144446 : Forces 17 181 17 [1,3,0,14,12,0,9,16,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step167134 : Forces 17 181 18 [1,3,0,14,12,0,9,0,10,15,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step175747 : Forces 17 181 19 [1,3,17,14,12,0,9,0,10,15,8,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d072a498a1cc40c61863083182),(4,p 0x42835841ab1ad5172d072a418a1cc40c61863083182),(12,p 0x10a0d60e6ac6b545ca41c99062873103186),(8,p 0x109ad615250722398a),(4,p 0x1ad69121071e318a),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step175748 : Forces 17 181 19 [1,3,17,14,12,18,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step175749 : Forces 17 181 19 [1,3,17,14,12,0,9,18,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 2 5 7 10 43 ?_
  decide +kernel

theorem step175750 : Forces 17 181 19 [1,3,17,14,12,0,9,0,10,15,8,16,18,6,5,2] [] Required := by
  refine collision 2 4 12 16 31 ?_
  decide +kernel

theorem step167135 : Forces 17 181 18 [1,3,17,14,12,0,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step175747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175748⟩, True.intro⟩, step175749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175750⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167136 : Forces 17 181 18 [1,3,0,14,12,17,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step167137 : Forces 17 181 18 [1,3,0,14,12,0,9,17,10,15,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step167138 : Forces 17 181 18 [1,3,0,14,12,0,9,0,10,15,8,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step144447 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167135⟩, True.intro⟩, True.intro⟩, step167136⟩, True.intro⟩, step167137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144448 : Forces 17 181 17 [1,3,0,14,12,0,9,0,10,15,8,0,16,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x85062c631431892e5a0e4c831439882c518828c2),(666,p 0xd98c59325071e398a24418820c2)] ?_
  decide +kernel

theorem step113935 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144444⟩, True.intro⟩, True.intro⟩, step144445⟩, True.intro⟩, step144446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144447⟩, step144448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113936 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step113937 : Forces 17 181 16 [1,3,0,14,12,0,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90500 : Forces 17 181 15 [1,3,0,14,12,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113932⟩, True.intro⟩, True.intro⟩, step113933⟩, True.intro⟩, step113934⟩, True.intro⟩, step113935⟩, True.intro⟩, step113936⟩, step113937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113938 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step113939 : Forces 17 181 16 [1,3,15,0,12,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step144449 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step144450 : Forces 17 181 17 [1,3,16,15,12,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 35 ?_
  decide +kernel

theorem step144451 : Forces 17 181 17 [1,3,0,15,12,14,9,16,10,0,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step144452 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,16,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step167139 : Forces 17 181 18 [1,3,0,15,12,14,9,0,10,0,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step167140 : Forces 17 181 18 [1,3,17,15,12,14,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 35 ?_
  decide +kernel

theorem step167141 : Forces 17 181 18 [1,3,0,15,12,14,9,17,10,0,8,16,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step167142 : Forces 17 181 18 [1,3,0,15,12,14,9,0,10,17,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 41 ?_
  decide +kernel

theorem step167143 : Forces 17 181 18 [1,3,0,15,12,14,9,0,10,0,8,16,17,6,5,2] [] Required := by
  refine collision 5 7 12 14 23 ?_
  decide +kernel

theorem step144453 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167141⟩, True.intro⟩, step167142⟩, True.intro⟩, True.intro⟩, step167143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144454 : Forces 17 181 17 [1,3,0,15,12,14,9,0,10,0,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step113940 : Forces 17 181 16 [1,3,0,15,12,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144451⟩, True.intro⟩, step144452⟩, True.intro⟩, step144453⟩, step144454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113941 : Forces 17 181 16 [1,3,0,0,12,14,9,15,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b3262922d4814a38f2c518828c2),(834,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step113942 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,15,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step113943 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step113944 : Forces 17 181 16 [1,3,0,0,12,14,9,0,10,0,8,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step90501 : Forces 17 181 15 [1,3,0,0,12,14,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113939⟩, step113940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113941⟩, True.intro⟩, step113942⟩, True.intro⟩, step113943⟩, step113944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90502 : Forces 17 181 15 [1,3,0,0,12,0,9,14,10,0,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x4309cc599314916a40a51c990628f2c518828c2),(834,p 0xeb263165ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step113945 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step113946 : Forces 17 181 16 [1,3,15,0,12,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step144455 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144456 : Forces 17 181 17 [1,3,16,15,12,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step167144 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167145 : Forces 17 181 18 [1,3,17,15,12,16,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step167146 : Forces 17 181 18 [1,3,0,15,12,16,9,17,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 27 ?_
  decide +kernel

theorem step167147 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167148 : Forces 17 181 18 [1,3,0,15,12,16,9,0,10,14,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144457 : Forces 17 181 17 [1,3,0,15,12,16,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167146⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167147⟩, step167148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144458 : Forces 17 181 17 [1,3,0,15,12,0,9,16,10,14,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144459 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144460 : Forces 17 181 17 [1,3,0,15,12,0,9,0,10,14,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step113947 : Forces 17 181 16 [1,3,0,15,12,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144456⟩, True.intro⟩, True.intro⟩, step144457⟩, True.intro⟩, step144458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144459⟩, step144460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113948 : Forces 17 181 16 [1,3,0,0,12,15,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step113949 : Forces 17 181 16 [1,3,0,0,12,0,9,15,10,14,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step144461 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,14,8,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step144462 : Forces 17 181 17 [1,3,16,0,12,0,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step167149 : Forces 17 181 18 [1,3,0,16,12,0,9,0,10,14,8,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step167150 : Forces 17 181 18 [1,3,17,16,12,0,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 37 ?_
  decide +kernel

theorem step175751 : Forces 17 181 19 [1,3,0,16,12,17,9,0,10,14,8,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step175752 : Forces 17 181 19 [1,3,18,16,12,17,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 1 4 9 12 37 ?_
  decide +kernel

theorem step175753 : Forces 17 181 19 [1,3,0,16,12,17,9,18,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 37 ?_
  decide +kernel

theorem step175754 : Forces 17 181 19 [1,3,0,16,12,17,9,0,10,14,8,15,18,6,5,2] [] Required := by
  refine collision 4 6 12 15 29 ?_
  decide +kernel

theorem step167151 : Forces 17 181 18 [1,3,0,16,12,17,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step175751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167152 : Forces 17 181 18 [1,3,0,16,12,0,9,17,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step167153 : Forces 17 181 18 [1,3,0,16,12,0,9,0,10,14,8,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144463 : Forces 17 181 17 [1,3,0,16,12,0,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step167149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167150⟩, True.intro⟩, True.intro⟩, step167151⟩, True.intro⟩, step167152⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144464 : Forces 17 181 17 [1,3,0,0,12,16,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step144465 : Forces 17 181 17 [1,3,0,0,12,0,9,16,10,14,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f34518828c2),(715,p 0xd6b478c628b1c318818c2),(714,p 0x18c61218c6)] ?_
  decide +kernel

theorem step144466 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,14,8,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step113950 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,8,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step144461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144462⟩, step144463⟩, True.intro⟩, step144464⟩, True.intro⟩, step144465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113951 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,14,8,0,15,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x10a0c58d62863125cb41c990628f2c518828c2),(953,p 0x3263164c841c78c628b1c318818c2),(952,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90503 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,14,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113946⟩, step113947⟩, True.intro⟩, step113948⟩, True.intro⟩, step113949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113950⟩, step113951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113952 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,0,8,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step113953 : Forces 17 181 16 [1,3,15,0,12,0,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step113954 : Forces 17 181 16 [1,3,0,15,12,0,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x2141ac1ed59931492e520e4c831439882c518828c2),(1,p 0x294a10840631818c6),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step144467 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,0,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step144468 : Forces 17 181 17 [1,3,16,0,12,15,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d6106acc98a497290712830841478a41852082902),(1667,p 0x14a5084202108)] ?_
  decide +kernel

theorem step144469 : Forces 17 181 17 [1,3,0,16,12,15,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a34518828c2),(1667,p 0x14a50842018c6)] ?_
  decide +kernel

theorem step144470 : Forces 17 181 17 [1,3,0,0,12,15,9,16,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x42835841ab3262922d4816a38f34518828c2),(1,p 0xd6b4b94a4891c318818c2),(2,p 0x294a1218c6)] ?_
  decide +kernel

theorem step144471 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,16,8,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step144472 : Forces 17 181 17 [1,3,0,0,12,15,9,0,10,0,8,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step113955 : Forces 17 181 16 [1,3,0,0,12,15,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144468⟩, step144469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144470⟩, True.intro⟩, step144471⟩, True.intro⟩, True.intro⟩, step144472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113956 : Forces 17 181 16 [1,3,0,0,12,0,9,15,10,0,8,14,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x2141ac1ed599314916a40a51c990628f2c518828c2),(834,p 0x6b5a5ca52478c628b1c318818c2)] ?_
  decide +kernel

theorem step144473 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,15,8,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step144474 : Forces 17 181 17 [1,3,16,0,12,0,9,0,10,15,8,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step144475 : Forces 17 181 17 [1,3,0,16,12,0,9,0,10,15,8,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x42835841ab2e520e4c831439882c518828c2),(1667,p 0x10840631818c6),(833,p 0x631818c6)] ?_
  decide +kernel

theorem step144476 : Forces 17 181 17 [1,3,0,0,12,16,9,0,10,15,8,14,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 37 ?_
  decide +kernel

theorem step144477 : Forces 17 181 17 [1,3,0,0,12,0,9,16,10,15,8,14,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step144478 : Forces 17 181 17 [1,3,0,0,12,0,9,0,10,15,8,14,16,6,5,2] [] Required := by
  refine collision 10 12 12 14 22 ?_
  decide +kernel

theorem step113957 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,15,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step144473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144474⟩, step144475⟩, True.intro⟩, step144476⟩, True.intro⟩, step144477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113958 : Forces 17 181 16 [1,3,0,0,12,0,9,0,10,0,8,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step90504 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,8,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step113952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113953⟩, step113954⟩, True.intro⟩, step113955⟩, True.intro⟩, step113956⟩, True.intro⟩, step113957⟩, True.intro⟩, True.intro⟩, step113958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90505 : Forces 17 181 15 [1,3,0,0,12,0,9,0,10,0,8,0,14,6,5,2] [] Required := by
  refine priced 10001 [(69,p 0x21418b3662925cb41c992628f34618830c2),(278,p 0x21418b3262925cb41c992628f34618830c2),(70,p 0x21418b3262925ca41c990628f2c518828c2),(139,p 0x21398b325a925ca41c990628f2c518828c2),(69,p 0x21398b325a925ca41c88e628d2c518828c2),(69,p 0x1b318b2e5a924c941c78e628b24418820c2),(903,p 0x1b318b2e5a924c841c78c628b1c318818c2),(70,p 0x19318b2e5a924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71691 : Forces 17 181 14 [1,3,0,0,12,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90499⟩, step90500⟩, True.intro⟩, step90501⟩, True.intro⟩, step90502⟩, True.intro⟩, step90503⟩, True.intro⟩, step90504⟩, step90505⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53633 : Forces 17 181 13 [1,3,0,0,12,0,9,0,10,0,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71691
  decide +kernel

end Pure17L181

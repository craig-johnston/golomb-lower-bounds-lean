import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step88458 : Forces 17 181 15 [1,3,0,12,0,0,8,0,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step88459 : Forces 17 181 15 [1,3,14,12,0,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step109654 : Forces 17 181 16 [1,3,0,12,14,0,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step109655 : Forces 17 181 16 [1,3,15,12,14,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062d098a49931072e518a24c41061873083982),(46,p 0x2185062d098a49931072a498a20c40e61863083182),(2,p 0x2185062cf98a4992d072a498a20c40e61863083182),(78,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(321,p 0x861418b3262925ca41c99062873103186),(379,p 0x42f98c5992d492a4a0e4473143188),(81,p 0x216cc62cc96a495250722398a),(308,p 0x2164c62cb96a49521071e398a),(14,p 0x1b318c14a51121071e318a),(29,p 0x1b318c14a508420318c),(978,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step138425 : Forces 17 181 17 [1,3,0,12,14,15,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138426 : Forces 17 181 17 [1,3,16,12,14,15,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(313,p 0x10c2831664c524b948389418420a),(937,p 0x85b318b325a9254941c420c),(312,p 0x42d98c5992d49264a0e)] ?_
  decide +kernel

theorem step138427 : Forces 17 181 17 [1,3,0,12,14,15,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step138428 : Forces 17 181 17 [1,3,0,12,14,15,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step138429 : Forces 17 181 17 [1,3,0,12,14,15,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step138430 : Forces 17 181 17 [1,3,0,12,14,15,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109656 : Forces 17 181 16 [1,3,0,12,14,15,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138427⟩, True.intro⟩, step138428⟩, True.intro⟩, step138429⟩, step138430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109657 : Forces 17 181 16 [1,3,0,12,14,0,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(227,p 0x2184e62cc98a48b5205a8e4c8314398834518828c2),(455,p 0x2184e62cc98a48b5205a8e4c831439882c518828c2),(227,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(227,p 0x42c98c5972d4922398a24418820c2),(228,p 0x318c14a50631818c6),(227,p 0xc630318c)] ?_
  decide +kernel

theorem step138431 : Forces 17 181 17 [1,3,0,12,14,0,8,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138432 : Forces 17 181 17 [1,3,16,12,14,0,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step138433 : Forces 17 181 17 [1,3,0,12,14,16,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138434 : Forces 17 181 17 [1,3,0,12,14,0,8,16,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138435 : Forces 17 181 17 [1,3,0,12,14,0,8,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138436 : Forces 17 181 17 [1,3,0,12,14,0,8,0,10,15,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(278,p 0x85062c6b1431892e5a0e4c831439882c518828c2),(278,p 0x426b16318a2a520e44731439882c518828c2),(833,p 0x3a6316318a2a4a0e447314318824418820c2)] ?_
  decide +kernel

theorem step109658 : Forces 17 181 16 [1,3,0,12,14,0,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138432⟩, True.intro⟩, True.intro⟩, step138433⟩, True.intro⟩, step138434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138435⟩, step138436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109659 : Forces 17 181 16 [1,3,0,12,14,0,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step109660 : Forces 17 181 16 [1,3,0,12,14,0,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88460 : Forces 17 181 15 [1,3,0,12,14,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109655⟩, True.intro⟩, True.intro⟩, step109656⟩, True.intro⟩, step109657⟩, True.intro⟩, step109658⟩, True.intro⟩, step109659⟩, step109660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109661 : Forces 17 181 16 [1,3,0,12,0,14,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step109662 : Forces 17 181 16 [1,3,15,12,0,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step138437 : Forces 17 181 17 [1,3,0,12,15,14,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138438 : Forces 17 181 17 [1,3,16,12,15,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(313,p 0x10c2831664c524b948389418420a),(937,p 0x85b318b325a9254941c420c),(312,p 0x42d98c5992d49264a0e)] ?_
  decide +kernel

theorem step138439 : Forces 17 181 17 [1,3,0,12,15,14,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(222,p 0x430a0c59b314918a40b51c528c3c718838c2),(667,p 0x2184e62cc98a48b520528e2c518828c2),(111,p 0x859318b2e5a9224418820c2)] ?_
  decide +kernel

theorem step162320 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,16,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162321 : Forces 17 181 18 [1,3,17,12,15,14,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step162322 : Forces 17 181 18 [1,3,0,12,15,14,8,17,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162323 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,16,9,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 26 ?_
  decide +kernel

theorem step162324 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,16,9,0,17,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x21418b18c50c624b948389418420a34518828c2),(1,p 0x6cc62c631454941c420c24418820c2)] ?_
  decide +kernel

theorem step138440 : Forces 17 181 17 [1,3,0,12,15,14,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162323⟩, step162324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162325 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162326 : Forces 17 181 18 [1,3,17,12,15,14,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step162327 : Forces 17 181 18 [1,3,0,12,15,14,8,17,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162328 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,17,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step162329 : Forces 17 181 18 [1,3,0,12,15,14,8,0,10,0,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step138441 : Forces 17 181 17 [1,3,0,12,15,14,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162327⟩, True.intro⟩, step162328⟩, True.intro⟩, True.intro⟩, step162329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138442 : Forces 17 181 17 [1,3,0,12,15,14,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step109663 : Forces 17 181 16 [1,3,0,12,15,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138439⟩, True.intro⟩, step138440⟩, True.intro⟩, step138441⟩, step138442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109664 : Forces 17 181 16 [1,3,0,12,0,14,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x10c2731664c5245a9029472239482c518828c2),(666,p 0x85b318b325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step138443 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step138444 : Forces 17 181 17 [1,3,16,12,0,14,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10b66316318a2a4a0e21061e2948),(1,p 0x42c98c59321071a2948)] ?_
  decide +kernel

theorem step162330 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,15,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step162331 : Forces 17 181 18 [1,3,17,12,16,14,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(1333,p 0x216cc62c631454941c420c),(667,p 0x85b318b26420e)] ?_
  decide +kernel

theorem step162332 : Forces 17 181 18 [1,3,0,12,16,14,8,17,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step173944 : Forces 17 181 19 [1,3,0,12,16,14,8,0,10,15,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173945 : Forces 17 181 19 [1,3,18,12,16,14,8,0,10,15,9,17,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step173946 : Forces 17 181 19 [1,3,0,12,16,14,8,18,10,15,9,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step173947 : Forces 17 181 19 [1,3,0,12,16,14,8,0,10,15,9,17,18,6,5,2] [] Required := by
  refine collision 9 11 12 14 24 ?_
  decide +kernel

theorem step162333 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,15,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step173944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173946⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173947⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162334 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,15,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138445 : Forces 17 181 17 [1,3,0,12,16,14,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step162330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162333⟩, step162334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138446 : Forces 17 181 17 [1,3,0,12,0,14,8,16,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138447 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138448 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,15,9,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109665 : Forces 17 181 16 [1,3,0,12,0,14,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138444⟩, True.intro⟩, step138445⟩, True.intro⟩, True.intro⟩, step138446⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138447⟩, step138448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138449 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290626394834618830c2),(4,p 0x2141ac20d59b31492e5a0e290622394834618830c2),(12,p 0x2141ac1cd59b31492e520e250622394834518828c2),(8,p 0x109ad6192d492a4a0e21061e294824418820c2),(4,p 0x35ad2e529244841c314a1c318818c2),(2,p 0x35ad14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step138450 : Forces 17 181 17 [1,3,16,12,0,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a497290712830f1ca40a51852882942),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step162335 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step173948 : Forces 17 181 19 [1,3,17,12,16,14,8,0,10,0,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a),(4,p 0x8506b083566cc524b96838a418420a),(12,p 0x8506b073566cc524b948389418420a),(8,p 0x2135ac325a9254941c420c),(4,p 0x1ad697294922420e),(2,p 0x1ad68a5284210)] ?_
  decide +kernel

theorem step173949 : Forces 17 181 19 [1,3,17,12,16,14,8,18,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 28 ?_
  decide +kernel

theorem step173950 : Forces 17 181 19 [1,3,17,12,16,14,8,0,10,18,9,15,0,6,5,2] [] Required := by
  refine collision 3 6 9 12 42 ?_
  decide +kernel

theorem step173951 : Forces 17 181 19 [1,3,17,12,16,14,8,0,10,0,9,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step162336 : Forces 17 181 18 [1,3,17,12,16,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173949⟩, True.intro⟩, step173950⟩, True.intro⟩, True.intro⟩, step173951⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162337 : Forces 17 181 18 [1,3,0,12,16,14,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step173952 : Forces 17 181 19 [1,3,0,12,16,14,8,0,10,17,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173953 : Forces 17 181 19 [1,3,18,12,16,14,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step173954 : Forces 17 181 19 [1,3,0,12,16,14,8,18,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 26 ?_
  decide +kernel

theorem step173955 : Forces 17 181 19 [1,3,0,12,16,14,8,0,10,17,9,15,18,6,5,2] [] Required := by
  refine collision 10 12 12 14 24 ?_
  decide +kernel

theorem step162338 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162339 : Forces 17 181 18 [1,3,0,12,16,14,8,0,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step138451 : Forces 17 181 17 [1,3,0,12,16,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162336⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162337⟩, True.intro⟩, step162338⟩, True.intro⟩, True.intro⟩, step162339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138452 : Forces 17 181 17 [1,3,0,12,0,14,8,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step162340 : Forces 17 181 18 [1,3,0,12,0,14,8,0,10,16,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step173956 : Forces 17 181 19 [1,3,17,12,0,14,8,0,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d071483131ca40c51862883142),(4,p 0x42835841ab1ad5172d071483111ca40c51862883142),(12,p 0x42835839ab1ad51729071283111ca40c51852882942),(8,p 0x2135ac2a4a0e21061e2948),(4,p 0x6b5a44841c314a),(2,p 0x1ad688420294a)] ?_
  decide +kernel

theorem step173957 : Forces 17 181 19 [1,3,17,12,18,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 40 ?_
  decide +kernel

theorem step173958 : Forces 17 181 19 [1,3,17,12,0,14,8,18,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step173959 : Forces 17 181 19 [1,3,17,12,0,14,8,0,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 2 4 12 15 29 ?_
  decide +kernel

theorem step162341 : Forces 17 181 18 [1,3,17,12,0,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173957⟩, True.intro⟩, True.intro⟩, step173958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173959⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173960 : Forces 17 181 19 [1,3,0,12,17,14,8,0,10,16,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step173961 : Forces 17 181 19 [1,3,18,12,17,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 50 ?_
  decide +kernel

theorem step173962 : Forces 17 181 19 [1,3,0,12,17,14,8,18,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 5 8 9 12 40 ?_
  decide +kernel

theorem step173963 : Forces 17 181 19 [1,3,0,12,17,14,8,0,10,16,9,15,18,6,5,2] [] Required := by
  refine collision 4 6 12 16 31 ?_
  decide +kernel

theorem step162342 : Forces 17 181 18 [1,3,0,12,17,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step173960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162343 : Forces 17 181 18 [1,3,0,12,0,14,8,17,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 25 ?_
  decide +kernel

theorem step162344 : Forces 17 181 18 [1,3,0,12,0,14,8,0,10,16,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x325a0e290626394834618830c2),(4,p 0x2e5a0e290622394834618830c2),(12,p 0x2e520e250622394834518828c2),(8,p 0x2a4a0e21061e294824418820c2),(4,p 0x44841c314a1c318818c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step138453 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162341⟩, True.intro⟩, step162342⟩, True.intro⟩, True.intro⟩, step162343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162344⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138454 : Forces 17 181 17 [1,3,0,12,0,14,8,0,10,0,9,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109666 : Forces 17 181 16 [1,3,0,12,0,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138450⟩, True.intro⟩, step138451⟩, True.intro⟩, True.intro⟩, step138452⟩, True.intro⟩, step138453⟩, True.intro⟩, True.intro⟩, step138454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109667 : Forces 17 181 16 [1,3,0,12,0,14,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(667,p 0x10a0c59931492e5a0e25062239482c518828c2),(333,p 0xd98c5972d49264a0e21061e294824418820c2),(333,p 0x6cc62cb96a49321071e294824418820c2)] ?_
  decide +kernel

theorem step88461 : Forces 17 181 15 [1,3,0,12,0,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109662⟩, True.intro⟩, step109663⟩, True.intro⟩, True.intro⟩, step109664⟩, True.intro⟩, step109665⟩, True.intro⟩, step109666⟩, step109667⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88462 : Forces 17 181 15 [1,3,0,12,0,0,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(762,p 0x4309cc599314916a40a51c9a239482c518828c2),(95,p 0x42f9ac5992d4916a40a51c9a239482c518828c2),(286,p 0x216cc62cc96a48a52089e294824418820c2),(95,p 0xeb263165ca52489a294824418820c2),(381,p 0x18c60a528318c)] ?_
  decide +kernel

theorem step109668 : Forces 17 181 16 [1,3,0,12,0,0,8,0,10,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step109669 : Forces 17 181 16 [1,3,15,12,0,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step138455 : Forces 17 181 17 [1,3,0,12,15,0,8,0,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138456 : Forces 17 181 17 [1,3,16,12,15,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step138457 : Forces 17 181 17 [1,3,0,12,15,16,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step138458 : Forces 17 181 17 [1,3,0,12,15,0,8,16,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step138459 : Forces 17 181 17 [1,3,0,12,15,0,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step138460 : Forces 17 181 17 [1,3,0,12,15,0,8,0,10,14,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109670 : Forces 17 181 16 [1,3,0,12,15,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138456⟩, True.intro⟩, True.intro⟩, step138457⟩, True.intro⟩, step138458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138459⟩, step138460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109671 : Forces 17 181 16 [1,3,0,12,0,15,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109672 : Forces 17 181 16 [1,3,0,12,0,0,8,15,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step109673 : Forces 17 181 16 [1,3,0,12,0,0,8,0,10,14,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109674 : Forces 17 181 16 [1,3,0,12,0,0,8,0,10,14,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10a0c58d62863125cb41c9a239482c518828c2),(800,p 0x74c62c631454941c89e314824418820c2),(267,p 0x3663164c841c79a294824418820c2),(800,p 0x1a294a)] ?_
  decide +kernel

theorem step88463 : Forces 17 181 15 [1,3,0,12,0,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109669⟩, True.intro⟩, step109670⟩, step109671⟩, True.intro⟩, step109672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109673⟩, step109674⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88464 : Forces 17 181 15 [1,3,0,12,0,0,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab3262925ca41c99e39482c518828c2),(1,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step88465 : Forces 17 181 15 [1,3,0,12,0,0,8,0,10,0,9,0,14,6,5,2] [] Required := by
  refine priced 10001 [(753,p 0x21398b325a925ca41c9a239482c518828c2),(286,p 0x21398b325a9254941c89e314824418820c2),(144,p 0x1b318b2e5a924c841c79e314824418820c2),(107,p 0x19318b2e5a924c841c79a294824418820c2)] ?_
  decide +kernel

theorem step71436 : Forces 17 181 14 [1,3,0,12,0,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88459⟩, True.intro⟩, step88460⟩, step88461⟩, True.intro⟩, step88462⟩, True.intro⟩, step88463⟩, True.intro⟩, step88464⟩, step88465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52777 : Forces 17 181 13 [1,3,0,12,0,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71436
  decide +kernel

theorem step88466 : Forces 17 181 15 [1,3,0,0,12,0,8,0,10,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step88467 : Forces 17 181 15 [1,3,14,0,12,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step109675 : Forces 17 181 16 [1,3,0,14,12,0,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step109676 : Forces 17 181 16 [1,3,15,14,12,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step138461 : Forces 17 181 17 [1,3,0,14,12,15,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138462 : Forces 17 181 17 [1,3,16,14,12,15,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(313,p 0x10c2831664c524b948389418420a),(937,p 0x85b318b325a9254941c420c),(312,p 0x42d98c5992d49264a0e)] ?_
  decide +kernel

theorem step138463 : Forces 17 181 17 [1,3,0,14,12,15,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 26 ?_
  decide +kernel

theorem step138464 : Forces 17 181 17 [1,3,0,14,12,15,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 35 ?_
  decide +kernel

theorem step138465 : Forces 17 181 17 [1,3,0,14,12,15,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step138466 : Forces 17 181 17 [1,3,0,14,12,15,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step109677 : Forces 17 181 16 [1,3,0,14,12,15,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138463⟩, True.intro⟩, step138464⟩, True.intro⟩, step138465⟩, step138466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109678 : Forces 17 181 16 [1,3,0,14,12,0,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(227,p 0x2184e62cc98a48b5205a8e4c8314398834518828c2),(455,p 0x2184e62cc98a48b5205a8e4c831439882c518828c2),(227,p 0x2184e62cc98a48b520528e4c831439882c518828c2),(227,p 0x42c98c5972d4922398a24418820c2),(228,p 0x318c14a50631818c6),(227,p 0xc630318c)] ?_
  decide +kernel

theorem step138467 : Forces 17 181 17 [1,3,0,14,12,0,8,0,10,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138468 : Forces 17 181 17 [1,3,16,14,12,0,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 34 ?_
  decide +kernel

theorem step138469 : Forces 17 181 17 [1,3,0,14,12,16,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138470 : Forces 17 181 17 [1,3,0,14,12,0,8,16,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138471 : Forces 17 181 17 [1,3,0,14,12,0,8,0,10,15,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step138472 : Forces 17 181 17 [1,3,0,14,12,0,8,0,10,15,9,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84f62c631431892e520e4c831439882c518828c2),(1,p 0xc98c59321071e318a24318818c2)] ?_
  decide +kernel

theorem step109679 : Forces 17 181 16 [1,3,0,14,12,0,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138468⟩, True.intro⟩, True.intro⟩, step138469⟩, True.intro⟩, step138470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138471⟩, step138472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109680 : Forces 17 181 16 [1,3,0,14,12,0,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step109681 : Forces 17 181 16 [1,3,0,14,12,0,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step88468 : Forces 17 181 15 [1,3,0,14,12,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109676⟩, True.intro⟩, True.intro⟩, step109677⟩, True.intro⟩, step109678⟩, True.intro⟩, step109679⟩, True.intro⟩, step109680⟩, step109681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109682 : Forces 17 181 16 [1,3,0,0,12,14,8,0,10,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step109683 : Forces 17 181 16 [1,3,15,0,12,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step138473 : Forces 17 181 17 [1,3,0,15,12,14,8,0,10,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step138474 : Forces 17 181 17 [1,3,16,15,12,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 34 ?_
  decide +kernel

theorem step138475 : Forces 17 181 17 [1,3,0,15,12,14,8,16,10,0,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 26 ?_
  decide +kernel

theorem step138476 : Forces 17 181 17 [1,3,0,15,12,14,8,0,10,16,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step162345 : Forces 17 181 18 [1,3,0,15,12,14,8,0,10,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162346 : Forces 17 181 18 [1,3,17,15,12,14,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine priced 14 [(1,p 0x10a0d6106ace98a4972d071483094144208)] ?_
  decide +kernel

theorem step162347 : Forces 17 181 18 [1,3,0,15,12,14,8,17,10,0,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162348 : Forces 17 181 18 [1,3,0,15,12,14,8,0,10,17,9,16,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162349 : Forces 17 181 18 [1,3,0,15,12,14,8,0,10,0,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step138477 : Forces 17 181 17 [1,3,0,15,12,14,8,0,10,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162347⟩, True.intro⟩, step162348⟩, True.intro⟩, True.intro⟩, step162349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138478 : Forces 17 181 17 [1,3,0,15,12,14,8,0,10,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109684 : Forces 17 181 16 [1,3,0,15,12,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138474⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138475⟩, True.intro⟩, step138476⟩, True.intro⟩, step138477⟩, step138478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109685 : Forces 17 181 16 [1,3,0,0,12,14,8,15,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 73 [(2,p 0x861418b3262922d4816a38f34518828c2),(2,p 0x861398b3262922d4816a38f34518828c2),(2,p 0x861398b3262922d4816a38f2c518828c2),(4,p 0x1d64c62cb94a48b1c318818c2),(1,p 0x1b318c14a5091c318818c2)] ?_
  decide +kernel

theorem step109686 : Forces 17 181 16 [1,3,0,0,12,14,8,0,10,15,9,0,0,6,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step138479 : Forces 17 181 17 [1,3,0,0,12,14,8,0,10,0,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step162350 : Forces 17 181 18 [1,3,16,0,12,14,8,0,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x10a0d6106acd98a4992d0714830941478c41862083102),(4,p 0x10a0d6106acd98a4972d0714830841478c41862083102),(12,p 0x10a0d60e6acd98a497290712830841478c41852082902),(8,p 0x426b5864b524a92838841858841842082102),(4,p 0x35ad2e529244841c2108),(2,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step162351 : Forces 17 181 18 [1,3,16,17,12,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x8506b07b5664c524b948389418420a),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step162352 : Forces 17 181 18 [1,3,16,0,12,14,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d599314916a40a51c78c41852082902),(715,p 0x735a5ca5242108),(1428,p 0xa5282108)] ?_
  decide +kernel

theorem step162353 : Forces 17 181 18 [1,3,16,0,12,14,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162354 : Forces 17 181 18 [1,3,16,0,12,14,8,0,10,0,9,15,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0xd98a4992d0714830941478c41862083102),(4,p 0xd98a4972d0714830841478c41862083102),(12,p 0xd98a497290712830841478c41852082902),(8,p 0x64b524a92838841858841842082102),(4,p 0x2e529244841c2108),(2,p 0x14a5084202108)] ?_
  decide +kernel

theorem step138480 : Forces 17 181 17 [1,3,16,0,12,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162351⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162352⟩, True.intro⟩, step162353⟩, True.intro⟩, True.intro⟩, step162354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162355 : Forces 17 181 18 [1,3,0,16,12,14,8,0,10,0,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step162356 : Forces 17 181 18 [1,3,17,16,12,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 12 [(1,p 0x8506b0835664c524b9683894184a0a)] ?_
  decide +kernel

theorem step162357 : Forces 17 181 18 [1,3,0,16,12,14,8,17,10,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x10a0d60e6acc98a48b520528e2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step162358 : Forces 17 181 18 [1,3,0,16,12,14,8,0,10,17,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 9 11 26 ?_
  decide +kernel

theorem step162359 : Forces 17 181 18 [1,3,0,16,12,14,8,0,10,0,9,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step138481 : Forces 17 181 17 [1,3,0,16,12,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step162355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162357⟩, True.intro⟩, step162358⟩, True.intro⟩, True.intro⟩, step162359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138482 : Forces 17 181 17 [1,3,0,0,12,14,8,16,10,0,9,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step138483 : Forces 17 181 17 [1,3,0,0,12,14,8,0,10,16,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 26 ?_
  decide +kernel

theorem step138484 : Forces 17 181 17 [1,3,0,0,12,14,8,0,10,0,9,15,16,6,5,2] [] Required := by
  refine collision 5 7 12 14 22 ?_
  decide +kernel

theorem step109687 : Forces 17 181 16 [1,3,0,0,12,14,8,0,10,0,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step138479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138480⟩, step138481⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138482⟩, True.intro⟩, step138483⟩, True.intro⟩, True.intro⟩, step138484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109688 : Forces 17 181 16 [1,3,0,0,12,14,8,0,10,0,9,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step88469 : Forces 17 181 15 [1,3,0,0,12,14,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109683⟩, step109684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109685⟩, True.intro⟩, step109686⟩, True.intro⟩, step109687⟩, step109688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88470 : Forces 17 181 15 [1,3,0,0,12,0,8,14,10,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x4309cc599314916a40b51c990628f2c518828c2),(477,p 0x366318294a0e63091c318818c2)] ?_
  decide +kernel

theorem step109689 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step109690 : Forces 17 181 16 [1,3,15,0,12,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step138485 : Forces 17 181 17 [1,3,0,15,12,0,8,0,10,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step138486 : Forces 17 181 17 [1,3,16,15,12,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59325071e398a)] ?_
  decide +kernel

theorem step138487 : Forces 17 181 17 [1,3,0,15,12,16,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step138488 : Forces 17 181 17 [1,3,0,15,12,0,8,16,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step162360 : Forces 17 181 18 [1,3,0,15,12,0,8,0,10,14,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step173964 : Forces 17 181 19 [1,3,17,15,12,0,8,0,10,14,9,16,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x42835841ab1ad5192d072a498a1cc40c61863083182),(4,p 0x42835841ab1ad5172d072a418a1cc40c61863083182),(12,p 0x10a0d60e6ac6b545ca41c99062873103186),(8,p 0x109ad615250722398a),(4,p 0x1ad69121071e318a),(2,p 0x1ad688420318c)] ?_
  decide +kernel

theorem step177191 : Forces 17 181 20 [1,3,17,15,12,18,8,0,10,14,9,16,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a),(4,p 0x2141ac20d58d6a8b96838a418420a),(12,p 0x2141ac1cd58d6a8b948389418420a),(8,p 0x426b5854941c420c),(4,p 0x35ad22420e),(2,p 0xd6b44210)] ?_
  decide +kernel

theorem step177192 : Forces 17 181 20 [1,3,17,15,12,18,8,19,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step177193 : Forces 17 181 20 [1,3,17,15,12,18,8,0,10,14,9,16,19,6,5,2] [] Required := by
  refine collision 2 4 12 16 32 ?_
  decide +kernel

theorem step173965 : Forces 17 181 19 [1,3,17,15,12,18,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step177191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177193⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173966 : Forces 17 181 19 [1,3,17,15,12,0,8,18,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 6 9 36 ?_
  decide +kernel

theorem step173967 : Forces 17 181 19 [1,3,17,15,12,0,8,0,10,14,9,16,18,6,5,2] [] Required := by
  refine collision 8 10 12 14 24 ?_
  decide +kernel

theorem step162361 : Forces 17 181 18 [1,3,17,15,12,0,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step173964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173965⟩, True.intro⟩, step173966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162362 : Forces 17 181 18 [1,3,0,15,12,17,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step162363 : Forces 17 181 18 [1,3,0,15,12,0,8,17,10,14,9,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step162364 : Forces 17 181 18 [1,3,0,15,12,0,8,0,10,14,9,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step138489 : Forces 17 181 17 [1,3,0,15,12,0,8,0,10,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step162360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162361⟩, True.intro⟩, True.intro⟩, step162362⟩, True.intro⟩, step162363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138490 : Forces 17 181 17 [1,3,0,15,12,0,8,0,10,14,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step109691 : Forces 17 181 16 [1,3,0,15,12,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step138485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138486⟩, True.intro⟩, True.intro⟩, step138487⟩, True.intro⟩, step138488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138489⟩, step138490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109692 : Forces 17 181 16 [1,3,0,0,12,15,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step109693 : Forces 17 181 16 [1,3,0,0,12,0,8,15,10,14,9,0,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step109694 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,14,9,15,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step109695 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,14,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3663164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step88471 : Forces 17 181 15 [1,3,0,0,12,0,8,0,10,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step109689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109690⟩, step109691⟩, True.intro⟩, step109692⟩, True.intro⟩, step109693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step109694⟩, step109695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109696 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step109697 : Forces 17 181 16 [1,3,15,0,12,0,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step109698 : Forces 17 181 16 [1,3,0,15,12,0,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c831439882c518828c2),(1,p 0x14a50631818c6)] ?_
  decide +kernel

theorem step109699 : Forces 17 181 16 [1,3,0,0,12,15,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step109700 : Forces 17 181 16 [1,3,0,0,12,0,8,15,10,0,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step138491 : Forces 17 181 17 [1,3,0,0,12,0,8,0,10,15,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step138492 : Forces 17 181 17 [1,3,16,0,12,0,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283583dab2e520e4c831478a41852082902),(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step138493 : Forces 17 181 17 [1,3,0,16,12,0,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c831439882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step138494 : Forces 17 181 17 [1,3,0,0,12,16,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138495 : Forces 17 181 17 [1,3,0,0,12,0,8,16,10,15,9,14,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step138496 : Forces 17 181 17 [1,3,0,0,12,0,8,0,10,15,9,14,16,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x64b41ca92628f34618830c2),(4,p 0x5cb41ca90628f34618830c2),(12,p 0x5ca41c990628f34518828c2),(8,p 0x54941c88e628b24418820c2),(4,p 0x44841c78c62891c318818c2),(2,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step109701 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,15,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step138491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138492⟩, step138493⟩, True.intro⟩, step138494⟩, True.intro⟩, step138495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109702 : Forces 17 181 16 [1,3,0,0,12,0,8,0,10,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step88472 : Forces 17 181 15 [1,3,0,0,12,0,8,0,10,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step109696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109697⟩, step109698⟩, True.intro⟩, step109699⟩, True.intro⟩, step109700⟩, True.intro⟩, step109701⟩, True.intro⟩, True.intro⟩, step109702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88473 : Forces 17 181 15 [1,3,0,0,12,0,8,0,10,0,9,0,14,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x21398b3662925ca41c990628f34518828c2),(1,p 0x19318b2e52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step71437 : Forces 17 181 14 [1,3,0,0,12,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88467⟩, step88468⟩, True.intro⟩, step88469⟩, True.intro⟩, step88470⟩, True.intro⟩, step88471⟩, True.intro⟩, step88472⟩, step88473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52778 : Forces 17 181 13 [1,3,0,0,12,0,8,0,10,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71437
  decide +kernel

end Pure17L181

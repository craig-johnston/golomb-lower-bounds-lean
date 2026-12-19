import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89274 : Forces 17 181 15 [1,3,0,12,0,0,10,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41caa6394834618830c2),(4,p 0x861418b3662925cb41caa2394834618830c2),(12,p 0x861398b3662925ca41c9a2394834518828c2),(8,p 0x85b318b325a9254941c89e294824418820c2),(4,p 0x1b64c62cb94a49121071e314a1c318818c2),(2,p 0x6cc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step89275 : Forces 17 181 15 [1,3,14,12,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630529421081a294a)] ?_
  decide +kernel

theorem step111229 : Forces 17 181 16 [1,3,0,12,14,0,10,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step111230 : Forces 17 181 16 [1,3,15,12,14,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9997 [(2,p 0x2185062d098a49931072e518a24c41061873083982),(46,p 0x2185062d098a49931072a498a20c40e61863083182),(2,p 0x2185062cf98a4992d072a498a20c40e61863083182),(78,p 0x2185062cd98a4972d072a418a1cc40c61863083182),(321,p 0x861418b3262925ca41c99062873103186),(379,p 0x42f98c5992d492a4a0e4473143188),(81,p 0x216cc62cc96a495250722398a),(308,p 0x2164c62cb96a49521071e398a),(14,p 0x1b318c14a51121071e318a),(29,p 0x1b318c14a508420318c),(978,p 0x318c14a508420318c)] ?_
  decide +kernel

theorem step140495 : Forces 17 181 17 [1,3,0,12,14,15,10,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140496 : Forces 17 181 17 [1,3,16,12,14,15,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140497 : Forces 17 181 17 [1,3,0,12,14,15,10,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step140498 : Forces 17 181 17 [1,3,0,12,14,15,10,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140499 : Forces 17 181 17 [1,3,0,12,14,15,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140500 : Forces 17 181 17 [1,3,0,12,14,15,10,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step111231 : Forces 17 181 16 [1,3,0,12,14,15,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140497⟩, True.intro⟩, step140498⟩, True.intro⟩, step140499⟩, step140500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111232 : Forces 17 181 16 [1,3,0,12,14,0,10,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62cc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step111233 : Forces 17 181 16 [1,3,0,12,14,0,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62c631431892e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step111234 : Forces 17 181 16 [1,3,0,12,14,0,10,0,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c731439882c518828c2),(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step111235 : Forces 17 181 16 [1,3,0,12,14,0,10,0,8,0,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89276 : Forces 17 181 15 [1,3,0,12,14,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111230⟩, True.intro⟩, True.intro⟩, step111231⟩, True.intro⟩, step111232⟩, True.intro⟩, step111233⟩, True.intro⟩, step111234⟩, step111235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111236 : Forces 17 181 16 [1,3,0,12,0,14,10,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290626394834618830c2),(4,p 0x430a0c59b31492e5a0e290622394834618830c2),(12,p 0x4309cc59b31492e520e250622394834518828c2),(8,p 0x42d98c5992d492a4a0e21061e294824418820c2),(4,p 0x6d9318b2e529244841c314a1c318818c2),(2,p 0x1b318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step111237 : Forces 17 181 16 [1,3,15,12,0,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420294a)] ?_
  decide +kernel

theorem step140501 : Forces 17 181 17 [1,3,0,12,15,14,10,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140502 : Forces 17 181 17 [1,3,16,12,15,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140503 : Forces 17 181 17 [1,3,0,12,15,14,10,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140504 : Forces 17 181 17 [1,3,0,12,15,14,10,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step163869 : Forces 17 181 18 [1,3,0,12,15,14,10,0,8,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163870 : Forces 17 181 18 [1,3,17,12,15,14,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 2 4 4 6 29 ?_
  decide +kernel

theorem step163871 : Forces 17 181 18 [1,3,0,12,15,14,10,17,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163872 : Forces 17 181 18 [1,3,0,12,15,14,10,0,8,17,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163873 : Forces 17 181 18 [1,3,0,12,15,14,10,0,8,0,9,16,17,6,5,2] [] Required := by
  refine collision 4 7 11 14 39 ?_
  decide +kernel

theorem step140505 : Forces 17 181 17 [1,3,0,12,15,14,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163871⟩, True.intro⟩, step163872⟩, True.intro⟩, True.intro⟩, step163873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140506 : Forces 17 181 17 [1,3,0,12,15,14,10,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step111238 : Forces 17 181 16 [1,3,0,12,15,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140503⟩, True.intro⟩, step140504⟩, True.intro⟩, step140505⟩, step140506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111239 : Forces 17 181 16 [1,3,0,12,0,14,10,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x10c2731664c5245a9029472239482c518828c2),(1,p 0x85b318b325a9229481e294824418820c2),(1,p 0x318c14a50529418c6)] ?_
  decide +kernel

theorem step111240 : Forces 17 181 16 [1,3,0,12,0,14,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step111241 : Forces 17 181 16 [1,3,0,12,0,14,10,0,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step111242 : Forces 17 181 16 [1,3,0,12,0,14,10,0,8,0,9,0,15,6,5,2] [] Required := by
  refine priced 10002 [(588,p 0x10a0c59931492e520e25062239482c518828c2),(588,p 0xe98c5972d492a4a0e21061e314824418820c2),(197,p 0x6cc62cb96a49321071e314824418820c2)] ?_
  decide +kernel

theorem step89277 : Forces 17 181 15 [1,3,0,12,0,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111237⟩, True.intro⟩, step111238⟩, True.intro⟩, True.intro⟩, step111239⟩, True.intro⟩, step111240⟩, True.intro⟩, step111241⟩, step111242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89278 : Forces 17 181 15 [1,3,0,12,0,0,10,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(857,p 0x4309cc599314916a40b51c9a239482c518828c2),(286,p 0x10b663165ca52489a294824418820c2),(571,p 0xc630529434529418c6)] ?_
  decide +kernel

theorem step111243 : Forces 17 181 16 [1,3,0,12,0,0,10,0,8,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step111244 : Forces 17 181 16 [1,3,15,12,0,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step111245 : Forces 17 181 16 [1,3,0,12,15,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(556,p 0x2184e62c631431892e520e4c731439882c518828c2),(555,p 0x217cd62c631431892e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step140507 : Forces 17 181 17 [1,3,0,12,0,15,10,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140508 : Forces 17 181 17 [1,3,16,12,0,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step140509 : Forces 17 181 17 [1,3,0,12,16,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 31 ?_
  decide +kernel

theorem step140510 : Forces 17 181 17 [1,3,0,12,0,15,10,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x2184e62c631431891e39482c518828c2),(666,p 0x10b66316318a1e314824418820c2),(667,p 0xc630294a)] ?_
  decide +kernel

theorem step140511 : Forces 17 181 17 [1,3,0,12,0,15,10,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140512 : Forces 17 181 17 [1,3,0,12,0,15,10,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111246 : Forces 17 181 16 [1,3,0,12,0,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140508⟩, True.intro⟩, step140509⟩, True.intro⟩, True.intro⟩, step140510⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140511⟩, step140512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111247 : Forces 17 181 16 [1,3,0,12,0,0,10,15,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step111248 : Forces 17 181 16 [1,3,0,12,0,0,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b073565ca41c99e39482c518828c2),(666,p 0x426b5854941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step111249 : Forces 17 181 16 [1,3,0,12,0,0,10,0,8,14,9,0,15,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0c58d62863125ca41c99e39482c518828c2),(4,p 0x3663164c841c79a294824318818c2),(4,p 0x1a294a)] ?_
  decide +kernel

theorem step89279 : Forces 17 181 15 [1,3,0,12,0,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111244⟩, True.intro⟩, step111245⟩, step111246⟩, True.intro⟩, step111247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111248⟩, step111249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89280 : Forces 17 181 15 [1,3,0,12,0,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283583dab3262925ca41c99e39482c518828c2),(2,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step89281 : Forces 17 181 15 [1,3,0,12,0,0,10,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x213d8b3262925ca41c99e39482c518828c2),(666,p 0x1b318b325a9254941c89e294824418820c2)] ?_
  decide +kernel

theorem step71538 : Forces 17 181 14 [1,3,0,12,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89275⟩, True.intro⟩, step89276⟩, step89277⟩, True.intro⟩, step89278⟩, True.intro⟩, step89279⟩, True.intro⟩, step89280⟩, step89281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53146 : Forces 17 181 13 [1,3,0,12,0,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71538
  decide +kernel

theorem step89282 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36629264b41ca92628f34618830c2),(4,p 0x861418b3662925cb41ca90628f34618830c2),(12,p 0x861398b3662925ca41c990628f34518828c2),(8,p 0x85b318b325a9254941c88e628b24418820c2),(4,p 0x6d9318b2e529244841c78c62891c318818c2),(2,p 0x6cc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89283 : Forces 17 181 15 [1,3,14,0,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x366318294a1084063182108)] ?_
  decide +kernel

theorem step111250 : Forces 17 181 16 [1,3,0,14,12,0,10,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e549314398834618830c2),(4,p 0x430a0c59b31492e5a0e548314398834618830c2),(12,p 0x4309cc59b31492e520e4c8314398834518828c2),(8,p 0x216cc62cc96a495250722398a24418820c2),(4,p 0x1b64c62cb94a49121071e318a1c318818c2),(2,p 0x1b318c14a508420318c1c318818c2)] ?_
  decide +kernel

theorem step111251 : Forces 17 181 16 [1,3,15,14,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a508420318c)] ?_
  decide +kernel

theorem step140513 : Forces 17 181 17 [1,3,0,14,12,15,10,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140514 : Forces 17 181 17 [1,3,16,14,12,15,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140515 : Forces 17 181 17 [1,3,0,14,12,15,10,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step140516 : Forces 17 181 17 [1,3,0,14,12,15,10,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140517 : Forces 17 181 17 [1,3,0,14,12,15,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140518 : Forces 17 181 17 [1,3,0,14,12,15,10,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111252 : Forces 17 181 16 [1,3,0,14,12,15,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140515⟩, True.intro⟩, step140516⟩, True.intro⟩, step140517⟩, step140518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111253 : Forces 17 181 16 [1,3,0,14,12,0,10,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x2184d62cc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step140519 : Forces 17 181 17 [1,3,0,14,12,0,10,0,8,15,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140520 : Forces 17 181 17 [1,3,16,14,12,0,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3ec98c59321071e318a)] ?_
  decide +kernel

theorem step140521 : Forces 17 181 17 [1,3,0,14,12,16,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step140522 : Forces 17 181 17 [1,3,0,14,12,0,10,16,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step140523 : Forces 17 181 17 [1,3,0,14,12,0,10,0,8,15,9,16,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c731439882c518828c2),(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step140524 : Forces 17 181 17 [1,3,0,14,12,0,10,0,8,15,9,0,16,6,5,2] [] Required := by
  refine priced 13 [(1,p 0x84f62c631431892e520e4c831439882c518828c2),(1,p 0xc98c59321071e318a24318818c2)] ?_
  decide +kernel

theorem step111254 : Forces 17 181 16 [1,3,0,14,12,0,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140520⟩, True.intro⟩, True.intro⟩, step140521⟩, True.intro⟩, step140522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140523⟩, step140524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111255 : Forces 17 181 16 [1,3,0,14,12,0,10,0,8,0,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c731439882c518828c2),(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step111256 : Forces 17 181 16 [1,3,0,14,12,0,10,0,8,0,9,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step89284 : Forces 17 181 15 [1,3,0,14,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111251⟩, True.intro⟩, True.intro⟩, step111252⟩, True.intro⟩, step111253⟩, True.intro⟩, step111254⟩, True.intro⟩, step111255⟩, step111256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111257 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b3149325a0e290612828f34618830c2),(4,p 0x430a0c59b31492e5a0e290610828f34618830c2),(12,p 0x4309cc59b31492e520e250610828f34518828c2),(8,p 0x216cc62cc96a495250710830b24418820c2),(4,p 0xdb263165ca52489083891c318818c2),(2,p 0x366318294a1084091c318818c2)] ?_
  decide +kernel

theorem step111258 : Forces 17 181 16 [1,3,15,0,12,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c14a5084202108)] ?_
  decide +kernel

theorem step140525 : Forces 17 181 17 [1,3,0,15,12,14,10,0,8,0,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c283166cc524c96838a4184a0a34618830c2),(4,p 0x10c283166cc524b96838a418420a34618830c2),(12,p 0x10c273166cc524b948389418420a34518828c2),(8,p 0x85b318b325a9254941c420c24418820c2),(4,p 0x36c98c597294922420e1c318818c2),(2,p 0xd98c60a52842101c318818c2)] ?_
  decide +kernel

theorem step140526 : Forces 17 181 17 [1,3,16,15,12,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(476,p 0x10c2831664c524b948389418420a),(476,p 0x42d98c5972d49264a0e),(477,p 0x42c98c5972d4926420e),(1904,p 0x18c60a5284210)] ?_
  decide +kernel

theorem step140527 : Forces 17 181 17 [1,3,0,15,12,14,10,16,8,0,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140528 : Forces 17 181 17 [1,3,0,15,12,14,10,0,8,16,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step163874 : Forces 17 181 18 [1,3,0,15,12,14,10,0,8,0,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c96838a4184a0a34618830c2),(4,p 0x8506b083566cc524b96838a418420a34618830c2),(12,p 0x8506b073566cc524b948389418420a34518828c2),(8,p 0x2135ac325a9254941c420c24418820c2),(4,p 0x1ad697294922420e1c318818c2),(2,p 0x1ad68a52842101c318818c2)] ?_
  decide +kernel

theorem step163875 : Forces 17 181 18 [1,3,17,15,12,14,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 36 ?_
  decide +kernel

theorem step163876 : Forces 17 181 18 [1,3,0,15,12,14,10,17,8,0,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163877 : Forces 17 181 18 [1,3,0,15,12,14,10,0,8,17,9,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step163878 : Forces 17 181 18 [1,3,0,15,12,14,10,0,8,0,9,16,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c96838a4184a0a34618830c2),(4,p 0x6cc524b96838a418420a34618830c2),(12,p 0x6cc524b948389418420a34518828c2),(8,p 0x325a9254941c420c24418820c2),(4,p 0x17294922420e1c318818c2),(2,p 0xa52842101c318818c2)] ?_
  decide +kernel

theorem step140529 : Forces 17 181 17 [1,3,0,15,12,14,10,0,8,0,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163876⟩, True.intro⟩, step163877⟩, True.intro⟩, True.intro⟩, step163878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140530 : Forces 17 181 17 [1,3,0,15,12,14,10,0,8,0,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step111259 : Forces 17 181 16 [1,3,0,15,12,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140527⟩, True.intro⟩, step140528⟩, True.intro⟩, step140529⟩, step140530⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111260 : Forces 17 181 16 [1,3,0,0,12,14,10,15,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x861398b3262922d4814a38f2c518828c2),(834,p 0x1d64c62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step111261 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step111262 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step111263 : Forces 17 181 16 [1,3,0,0,12,14,10,0,8,0,9,0,15,6,5,2] [] Required := by
  refine collision 4 6 12 15 26 ?_
  decide +kernel

theorem step89285 : Forces 17 181 15 [1,3,0,0,12,14,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111258⟩, step111259⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111260⟩, True.intro⟩, step111261⟩, True.intro⟩, step111262⟩, step111263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89286 : Forces 17 181 15 [1,3,0,0,12,0,10,14,8,0,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(175,p 0x4309cc599314916a40b51c990628f2c518828c2),(702,p 0x4309cc599314916a40a51c990628f2c518828c2),(176,p 0x216cc62cb96a48a52088e628b24418820c2),(351,p 0xdb263165ca52478c62891c318818c2)] ?_
  decide +kernel

theorem step111264 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,14,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111265 : Forces 17 181 16 [1,3,15,0,12,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step140531 : Forces 17 181 17 [1,3,0,15,12,0,10,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140532 : Forces 17 181 17 [1,3,16,15,12,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 31 ?_
  decide +kernel

theorem step163879 : Forces 17 181 18 [1,3,0,15,12,16,10,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163880 : Forces 17 181 18 [1,3,17,15,12,16,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x859318b264a0e)] ?_
  decide +kernel

theorem step163881 : Forces 17 181 18 [1,3,0,15,12,16,10,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step163882 : Forces 17 181 18 [1,3,0,15,12,16,10,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step163883 : Forces 17 181 18 [1,3,0,15,12,16,10,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step140533 : Forces 17 181 17 [1,3,0,15,12,16,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163882⟩, step163883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140534 : Forces 17 181 17 [1,3,0,15,12,0,10,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x859318b1e398a24418820c2),(303,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step163884 : Forces 17 181 18 [1,3,0,15,12,0,10,0,8,14,9,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step163885 : Forces 17 181 18 [1,3,17,15,12,0,10,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 1 5 8 12 47 ?_
  decide +kernel

theorem step163886 : Forces 17 181 18 [1,3,0,15,12,17,10,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 39 ?_
  decide +kernel

theorem step163887 : Forces 17 181 18 [1,3,0,15,12,0,10,17,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 25 ?_
  decide +kernel

theorem step163888 : Forces 17 181 18 [1,3,0,15,12,0,10,0,8,14,9,16,17,6,5,2] [] Required := by
  refine collision 9 11 12 14 23 ?_
  decide +kernel

theorem step140535 : Forces 17 181 17 [1,3,0,15,12,0,10,0,8,14,9,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163885⟩, True.intro⟩, True.intro⟩, step163886⟩, True.intro⟩, step163887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140536 : Forces 17 181 17 [1,3,0,15,12,0,10,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step111266 : Forces 17 181 16 [1,3,0,15,12,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140532⟩, True.intro⟩, True.intro⟩, step140533⟩, True.intro⟩, step140534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140535⟩, step140536⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140537 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,14,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140538 : Forces 17 181 17 [1,3,16,0,12,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084202108)] ?_
  decide +kernel

theorem step163889 : Forces 17 181 18 [1,3,0,16,12,15,10,0,8,14,9,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163890 : Forces 17 181 18 [1,3,17,16,12,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 0 4 4 7 37 ?_
  decide +kernel

theorem step163891 : Forces 17 181 18 [1,3,0,16,12,15,10,17,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 25 ?_
  decide +kernel

theorem step174432 : Forces 17 181 19 [1,3,0,16,12,15,10,0,8,14,9,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174433 : Forces 17 181 19 [1,3,18,16,12,15,10,0,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step174434 : Forces 17 181 19 [1,3,0,16,12,15,10,18,8,14,9,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 26 ?_
  decide +kernel

theorem step174435 : Forces 17 181 19 [1,3,0,16,12,15,10,0,8,14,9,17,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163892 : Forces 17 181 18 [1,3,0,16,12,15,10,0,8,14,9,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174433⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163893 : Forces 17 181 18 [1,3,0,16,12,15,10,0,8,14,9,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step140539 : Forces 17 181 17 [1,3,0,16,12,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163892⟩, step163893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140540 : Forces 17 181 17 [1,3,0,0,12,15,10,16,8,14,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(833,p 0x10c27316318a18c48f2c518828c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step140541 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,14,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140542 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,14,9,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111267 : Forces 17 181 16 [1,3,0,0,12,15,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140538⟩, step140539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140541⟩, step140542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111268 : Forces 17 181 16 [1,3,0,0,12,0,10,15,8,14,9,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step140543 : Forces 17 181 17 [1,3,0,0,12,0,10,0,8,14,9,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140544 : Forces 17 181 17 [1,3,16,0,12,0,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad1084063182108)] ?_
  decide +kernel

theorem step163894 : Forces 17 181 18 [1,3,0,16,12,0,10,0,8,14,9,15,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step163895 : Forces 17 181 18 [1,3,17,16,12,0,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x42835839ab2e520e4c73143988),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step174436 : Forces 17 181 19 [1,3,0,16,12,17,10,0,8,14,9,15,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174437 : Forces 17 181 19 [1,3,18,16,12,17,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 38 ?_
  decide +kernel

theorem step174438 : Forces 17 181 19 [1,3,0,16,12,17,10,18,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 28 ?_
  decide +kernel

theorem step174439 : Forces 17 181 19 [1,3,0,16,12,17,10,0,8,14,9,15,18,6,5,2] [] Required := by
  refine collision 8 11 12 16 31 ?_
  decide +kernel

theorem step163896 : Forces 17 181 18 [1,3,0,16,12,17,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step174436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174438⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163897 : Forces 17 181 18 [1,3,0,16,12,0,10,17,8,14,9,15,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d60f6ac6b544c831439882c518828c2),(2500,p 0x631818c6)] ?_
  decide +kernel

theorem step163898 : Forces 17 181 18 [1,3,0,16,12,0,10,0,8,14,9,15,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step140545 : Forces 17 181 17 [1,3,0,16,12,0,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step163894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163895⟩, True.intro⟩, True.intro⟩, step163896⟩, True.intro⟩, step163897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140546 : Forces 17 181 17 [1,3,0,0,12,16,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140547 : Forces 17 181 17 [1,3,0,0,12,0,10,16,8,14,9,15,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step140548 : Forces 17 181 17 [1,3,0,0,12,0,10,0,8,14,9,15,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step111269 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,14,9,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140544⟩, step140545⟩, True.intro⟩, step140546⟩, True.intro⟩, step140547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140548⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111270 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,14,9,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89287 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,14,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111265⟩, step111266⟩, True.intro⟩, step111267⟩, True.intro⟩, step111268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111269⟩, step111270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111271 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,0,9,14,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41ca92628f34618830c2),(4,p 0x42835841ab3662925cb41ca90628f34618830c2),(12,p 0x42835839ab3662925ca41c990628f34518828c2),(8,p 0x2135ac325a9254941c88e628b24418820c2),(4,p 0x35ad2e529244841c78c62891c318818c2),(2,p 0xd6b4529421080c63091c318818c2)] ?_
  decide +kernel

theorem step111272 : Forces 17 181 16 [1,3,15,0,12,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a294a1084063182108)] ?_
  decide +kernel

theorem step111273 : Forces 17 181 16 [1,3,0,15,12,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e4c731439882c518828c2),(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step140549 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,0,9,14,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140550 : Forces 17 181 17 [1,3,16,0,12,15,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x10a0d6106acc98a497290712830841478a41852082902),(1667,p 0x14a5084202108)] ?_
  decide +kernel

theorem step140551 : Forces 17 181 17 [1,3,0,16,12,15,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x8506b0735664c524b948389418420a2c518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step140552 : Forces 17 181 17 [1,3,0,0,12,15,10,16,8,0,9,14,0,6,5,2] [] Required := by
  refine priced 5002 [(435,p 0x4283583dab3262922d4814a38f2c518828c2),(217,p 0xd6b4b94a4891c318818c2),(435,p 0x294a1218c6)] ?_
  decide +kernel

theorem step140553 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,16,9,14,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step140554 : Forces 17 181 17 [1,3,0,0,12,15,10,0,8,0,9,14,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step111274 : Forces 17 181 16 [1,3,0,0,12,15,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step140549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140550⟩, step140551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140552⟩, True.intro⟩, step140553⟩, True.intro⟩, True.intro⟩, step140554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111275 : Forces 17 181 16 [1,3,0,0,12,0,10,15,8,0,9,14,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 23 ?_
  decide +kernel

theorem step111276 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,15,9,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 23 ?_
  decide +kernel

theorem step111277 : Forces 17 181 16 [1,3,0,0,12,0,10,0,8,0,9,14,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41ca92628f34618830c2),(4,p 0x3662925cb41ca90628f34618830c2),(12,p 0x3662925ca41c990628f34518828c2),(8,p 0x325a9254941c88e628b24418820c2),(4,p 0x2e529244841c78c62891c318818c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step89288 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,0,9,14,0,6,5,2] [] Required := by
  refine splitGap ?_ step111271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111272⟩, step111273⟩, True.intro⟩, step111274⟩, True.intro⟩, step111275⟩, True.intro⟩, step111276⟩, True.intro⟩, True.intro⟩, step111277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89289 : Forces 17 181 15 [1,3,0,0,12,0,10,0,8,0,9,0,14,6,5,2] [] Required := by
  refine priced 9999 [(408,p 0x21418b3662925ca41c992628f34518828c2),(408,p 0x21398b3262925ca41c990628f34518828c2),(408,p 0x318c2e52924c841c78c628b1c318818c2),(205,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step71539 : Forces 17 181 14 [1,3,0,0,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89283⟩, step89284⟩, True.intro⟩, step89285⟩, True.intro⟩, step89286⟩, True.intro⟩, step89287⟩, True.intro⟩, step89288⟩, step89289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53147 : Forces 17 181 13 [1,3,0,0,12,0,10,0,8,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71539
  decide +kernel

end Pure17L181

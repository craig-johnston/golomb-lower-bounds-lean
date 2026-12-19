import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89162 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,12,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89163 : Forces 17 181 15 [1,3,14,0,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step111019 : Forces 17 181 16 [1,3,0,14,0,0,9,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step111020 : Forces 17 181 16 [1,3,15,14,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step111021 : Forces 17 181 16 [1,3,0,14,15,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10001 [(333,p 0x2184e62c631431892e5a0e4c831439882c518828c2),(334,p 0x2184e62c631431892e520e4c731439882c518828c2),(666,p 0x85b318b18c51525071e398a24418820c2),(667,p 0xc630318c)] ?_
  decide +kernel

theorem step140225 : Forces 17 181 17 [1,3,0,14,0,15,9,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140226 : Forces 17 181 17 [1,3,16,14,0,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 30 ?_
  decide +kernel

theorem step140227 : Forces 17 181 17 [1,3,0,14,16,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step140228 : Forces 17 181 17 [1,3,0,14,0,15,9,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140229 : Forces 17 181 17 [1,3,0,14,0,15,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x42835839ab2e520e25061e39482c518828c2),(666,p 0x2135ac2a4a0e21061e294824418820c2)] ?_
  decide +kernel

theorem step140230 : Forces 17 181 17 [1,3,0,14,0,15,9,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111022 : Forces 17 181 16 [1,3,0,14,0,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140226⟩, True.intro⟩, step140227⟩, True.intro⟩, True.intro⟩, step140228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140229⟩, step140230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111023 : Forces 17 181 16 [1,3,0,14,0,0,9,15,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10c28316358a18c48c620aa639482c518828c2),(4,p 0x42d98c58c62889e294824418820c2),(2,p 0x318c1a294a)] ?_
  decide +kernel

theorem step111024 : Forces 17 181 16 [1,3,0,14,0,0,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 10001 [(667,p 0x8506b073565ca41c99e39482c518828c2),(666,p 0x426b5854941c89e294824418820c2),(1334,p 0x1a294a)] ?_
  decide +kernel

theorem step111025 : Forces 17 181 16 [1,3,0,14,0,0,9,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x10a0c58d62863125ca41c99e39482c518828c2),(4,p 0x3663164c841c79a294824318818c2),(4,p 0x1a294a)] ?_
  decide +kernel

theorem step89164 : Forces 17 181 15 [1,3,0,14,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111020⟩, True.intro⟩, step111021⟩, step111022⟩, True.intro⟩, step111023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111024⟩, step111025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111026 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111027 : Forces 17 181 16 [1,3,15,0,14,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step140231 : Forces 17 181 17 [1,3,0,15,14,0,9,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step140232 : Forces 17 181 17 [1,3,16,15,14,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140233 : Forces 17 181 17 [1,3,0,15,14,16,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step140234 : Forces 17 181 17 [1,3,0,15,14,0,9,16,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x4309cc58c62863124c831439882c518828c2),(1,p 0x216cc62c631444731431882c418820c2),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step140235 : Forces 17 181 17 [1,3,0,15,14,0,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine priced 10000 [(333,p 0x42835839ab2e5a0e4c831439882c518828c2),(334,p 0x42835839ab2e520e4c731439882c518828c2),(666,p 0x109ad61525071e398a24418820c2)] ?_
  decide +kernel

theorem step140236 : Forces 17 181 17 [1,3,0,15,14,0,9,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step111028 : Forces 17 181 16 [1,3,0,15,14,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140232⟩, True.intro⟩, True.intro⟩, step140233⟩, True.intro⟩, step140234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140235⟩, step140236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140237 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140238 : Forces 17 181 17 [1,3,16,0,14,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140239 : Forces 17 181 17 [1,3,0,16,14,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step140240 : Forces 17 181 17 [1,3,0,0,14,15,9,16,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step140241 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140242 : Forces 17 181 17 [1,3,0,0,14,15,9,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step111029 : Forces 17 181 16 [1,3,0,0,14,15,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140238⟩, step140239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140241⟩, step140242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111030 : Forces 17 181 16 [1,3,0,0,14,0,9,15,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(417,p 0x8613d8b18c50c624990628f2c518828c2),(416,p 0x861358b18c50c624990628f2c518828c2),(834,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140243 : Forces 17 181 17 [1,3,0,0,14,0,9,0,8,12,10,15,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10a0d6106ac6b5464b41ca92628f34618830c2),(4,p 0x10a0d6106ac6b545cb41ca90628f34618830c2),(12,p 0x10a0d60e6ac6b545ca41c990628f34518828c2),(8,p 0x426b5854941c88e628b24418820c2),(4,p 0x6b5a44841c78c62891c318818c2),(2,p 0x6b5a21080c63091c318818c2)] ?_
  decide +kernel

theorem step140244 : Forces 17 181 17 [1,3,16,0,14,0,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140245 : Forces 17 181 17 [1,3,0,16,14,0,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step140246 : Forces 17 181 17 [1,3,0,0,14,16,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step140247 : Forces 17 181 17 [1,3,0,0,14,0,9,16,8,12,10,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step140248 : Forces 17 181 17 [1,3,0,0,14,0,9,0,8,12,10,15,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111031 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine splitGap ?_ step140243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140244⟩, step140245⟩, True.intro⟩, step140246⟩, True.intro⟩, step140247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111032 : Forces 17 181 16 [1,3,0,0,14,0,9,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89165 : Forces 17 181 15 [1,3,0,0,14,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111027⟩, step111028⟩, True.intro⟩, step111029⟩, True.intro⟩, step111030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111031⟩, step111032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111033 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,12,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step111034 : Forces 17 181 16 [1,3,15,0,0,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step140249 : Forces 17 181 17 [1,3,0,15,0,14,9,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step140250 : Forces 17 181 17 [1,3,16,15,0,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step140251 : Forces 17 181 17 [1,3,0,15,16,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step140252 : Forces 17 181 17 [1,3,0,15,0,14,9,16,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x10ba6316318a1e314824418820c2),(1666,p 0xc630294a)] ?_
  decide +kernel

theorem step163730 : Forces 17 181 18 [1,3,0,15,0,14,9,0,8,12,10,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e290626394834618830c2),(4,p 0x8506b0835635aa2e5a0e290622394834618830c2),(12,p 0x8506b0735635aa2e520e250622394834518828c2),(8,p 0x2135ac2a4a0e21061e294824418820c2),(4,p 0x6b5a44841c314a1c318818c2),(2,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step163731 : Forces 17 181 18 [1,3,17,15,0,14,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163732 : Forces 17 181 18 [1,3,0,15,17,14,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step163733 : Forces 17 181 18 [1,3,0,15,0,14,9,17,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step163734 : Forces 17 181 18 [1,3,0,15,0,14,9,0,8,12,10,16,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step140253 : Forces 17 181 17 [1,3,0,15,0,14,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step163730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163731⟩, True.intro⟩, step163732⟩, True.intro⟩, True.intro⟩, step163733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163734⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140254 : Forces 17 181 17 [1,3,0,15,0,14,9,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 9 11 12 14 22 ?_
  decide +kernel

theorem step111035 : Forces 17 181 16 [1,3,0,15,0,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140250⟩, True.intro⟩, step140251⟩, True.intro⟩, True.intro⟩, step140252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140253⟩, step140254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140255 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,12,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step140256 : Forces 17 181 17 [1,3,16,0,15,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step163735 : Forces 17 181 18 [1,3,0,16,15,14,9,0,8,12,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step163736 : Forces 17 181 18 [1,3,17,16,15,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step163737 : Forces 17 181 18 [1,3,0,16,15,14,9,17,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step174343 : Forces 17 181 19 [1,3,0,16,15,14,9,0,8,12,10,17,0,6,5,2] [18] Required := by
  refine priced 282 [(4,p 0x2141ac20d58d6a8c96838a4184a0a34618830c2),(4,p 0x2141ac20d58d6a8b96838a418420a34618830c2),(12,p 0x2141ac1cd58d6a8b948389418420a34518828c2),(8,p 0x426b5854941c420c24418820c2),(4,p 0x35ad22420e1c318818c2),(2,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step174344 : Forces 17 181 19 [1,3,18,16,15,14,9,0,8,12,10,17,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step174345 : Forces 17 181 19 [1,3,0,16,15,14,9,18,8,12,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step174346 : Forces 17 181 19 [1,3,0,16,15,14,9,0,8,12,10,17,18,6,5,2] [] Required := by
  refine collision 3 5 12 16 31 ?_
  decide +kernel

theorem step163738 : Forces 17 181 18 [1,3,0,16,15,14,9,0,8,12,10,17,0,6,5,2] [] Required := by
  refine splitGap ?_ step174343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174346⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163739 : Forces 17 181 18 [1,3,0,16,15,14,9,0,8,12,10,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step140257 : Forces 17 181 17 [1,3,0,16,15,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step163735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163738⟩, step163739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140258 : Forces 17 181 17 [1,3,0,0,15,14,9,16,8,12,10,0,0,6,5,2] [] Required := by
  refine priced 10004 [(139,p 0x2185062c8314358918c41134618830c2),(278,p 0x2185062c7314318918c41134618830c2),(416,p 0x85b318b18c50d24418820c2),(834,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step140259 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,12,10,16,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140260 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,12,10,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step111036 : Forces 17 181 16 [1,3,0,0,15,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140256⟩, step140257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140259⟩, step140260⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111037 : Forces 17 181 16 [1,3,0,0,0,14,9,15,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step111038 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,12,10,15,0,6,5,2] [] Required := by
  refine priced 9996 [(317,p 0x2141ac20d5906a8835264c41c5a0c5513c718838c2),(635,p 0x426b5854941c420c3cb24418820c2),(477,p 0xd6b442102c91c318818c2),(952,p 0x162108)] ?_
  decide +kernel

theorem step111039 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,12,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x19318b26420e34b1c318818c2)] ?_
  decide +kernel

theorem step89166 : Forces 17 181 15 [1,3,0,0,0,14,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111034⟩, step111035⟩, step111036⟩, True.intro⟩, True.intro⟩, step111037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111038⟩, step111039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89167 : Forces 17 181 15 [1,3,0,0,0,0,9,14,8,12,10,0,0,6,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step89168 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,12,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x2141ac20d58d6a8b96839344f2c518828c2),(666,p 0xd6b4990838f2c91c318818c2),(667,p 0x35ad10840d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step89169 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,12,10,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71524 : Forces 17 181 14 [1,3,0,0,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89163⟩, step89164⟩, step89165⟩, step89166⟩, True.intro⟩, step89167⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89168⟩, step89169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53087 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,12,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71524
  decide +kernel

theorem step89170 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,0,10,12,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b083566cc524c9683954cf34618830c2),(4,p 0x8506b083566cc524b96839544f34618830c2),(12,p 0x8506b073566cc524b94839344f34518828c2),(8,p 0x426b5864b524a9283913cb24418820c2),(4,p 0x6b5a5ca524890838f3491c318818c2),(2,p 0x6b5a294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step89171 : Forces 17 181 15 [1,3,14,0,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084206962108)] ?_
  decide +kernel

theorem step89172 : Forces 17 181 15 [1,3,0,14,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x4283583dab3262925ca41c99e39482c518828c2),(2,p 0xa528421034529418c6)] ?_
  decide +kernel

theorem step89173 : Forces 17 181 15 [1,3,0,0,14,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x42835841ab3262925ca41c990628f2c518828c2),(1,p 0xd6b4b94a49321070e63091c318818c2),(2,p 0xa528421018c61218c6),(2,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step111040 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,0,10,12,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835841ab36629264b41c520c4cf34618830c2),(4,p 0x42835841ab3662925cb41c520c44f34618830c2),(12,p 0x42835839ab3662925ca41c4a0c44f34518828c2),(8,p 0x2135ac325a9254941c420c3cb24418820c2),(4,p 0x1ad697294922420e3491c318818c2),(2,p 0x1ad68a52842102c91c318818c2)] ?_
  decide +kernel

theorem step111041 : Forces 17 181 16 [1,3,15,0,0,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b452942108162108)] ?_
  decide +kernel

theorem step111042 : Forces 17 181 16 [1,3,0,15,0,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x2141ac1cd59931492e520e25061e39482c518828c2),(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step140261 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,0,10,12,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac20d59b3149325a0e290612828f34618830c2),(4,p 0x2141ac20d59b31492e5a0e290610828f34618830c2),(12,p 0x2141ac1cd59b31492e520e250610828f34518828c2),(8,p 0x84d6b0c96a495250710830b24418820c2),(4,p 0x6b5a5ca52489083891c318818c2),(2,p 0x6b5a294a1084091c318818c2)] ?_
  decide +kernel

theorem step140262 : Forces 17 181 17 [1,3,16,0,15,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad14a5084202108)] ?_
  decide +kernel

theorem step140263 : Forces 17 181 17 [1,3,0,16,15,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 9997 [(833,p 0x8506b0835664c524b948389418420a2c518828c2),(1667,p 0x14a50842018c6),(833,p 0xa52818c6)] ?_
  decide +kernel

theorem step140264 : Forces 17 181 17 [1,3,0,0,15,14,9,16,8,0,10,12,0,6,5,2] [] Required := by
  refine priced 5002 [(435,p 0x4283583dab3262922d4814a38f2c518828c2),(217,p 0xd6b4b94a4891c318818c2),(435,p 0x294a1218c6)] ?_
  decide +kernel

theorem step140265 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,16,10,12,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 38 ?_
  decide +kernel

theorem step140266 : Forces 17 181 17 [1,3,0,0,15,14,9,0,8,0,10,12,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step111043 : Forces 17 181 16 [1,3,0,0,15,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step140261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140262⟩, step140263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140264⟩, True.intro⟩, step140265⟩, True.intro⟩, True.intro⟩, step140266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111044 : Forces 17 181 16 [1,3,0,0,0,14,9,15,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step111045 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,15,10,12,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step111046 : Forces 17 181 16 [1,3,0,0,0,14,9,0,8,0,10,12,15,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x36629264b41c520c4cf34618830c2),(4,p 0x3662925cb41c520c44f34618830c2),(12,p 0x3662925ca41c4a0c44f34518828c2),(8,p 0x325a9254941c420c3cb24418820c2),(4,p 0x17294922420e3491c318818c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step89174 : Forces 17 181 15 [1,3,0,0,0,14,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step111040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111041⟩, step111042⟩, step111043⟩, True.intro⟩, True.intro⟩, step111044⟩, True.intro⟩, step111045⟩, True.intro⟩, True.intro⟩, step111046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89175 : Forces 17 181 15 [1,3,0,0,0,0,9,14,8,0,10,12,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 22 ?_
  decide +kernel

theorem step89176 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,14,10,12,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step89177 : Forces 17 181 15 [1,3,0,0,0,0,9,0,8,0,10,12,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x6cc524c9683954cf34618830c2),(4,p 0x6cc524b96839544f34618830c2),(12,p 0x6cc524b94839344f34518828c2),(8,p 0x64b524a9283913cb24418820c2),(4,p 0x5ca524890838f3491c318818c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step71525 : Forces 17 181 14 [1,3,0,0,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine splitGap ?_ step89170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89171⟩, step89172⟩, step89173⟩, step89174⟩, True.intro⟩, step89175⟩, True.intro⟩, step89176⟩, True.intro⟩, True.intro⟩, step89177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53088 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,0,10,12,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71525
  decide +kernel

theorem step53089 : Forces 17 181 13 [1,3,0,0,0,0,9,0,8,0,10,0,12,6,5,2] [] Required := by
  refine priced 10001 [(488,p 0x4283166cc524b96839344f2c518828c2),(488,p 0x3a63165cb52499283913cb24418820c2),(487,p 0x3663165ca524992838f3cb24318818c2),(244,p 0x6318294a10840d2c91c318818c2),(976,p 0xa5286962108)] ?_
  decide +kernel

theorem step11881 : Forces 17 181 11 [1,3,0,0,0,0,9,0,8,0,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(952,p 0x10a0d61d64c524b94839344f2c518828c2),(477,p 0x6b5a655294910840f2c91c318818c2),(476,p 0x5ca528318c)] ?_
  decide +kernel

theorem step11882 : Forces 17 181 11 [1,3,0,0,0,0,9,0,8,0,0,0,10,6,5,2] [] Required := by
  refine priced 10001 [(148,p 0x86184c524c9683954cf34618830c2),(51,p 0x8616cc524b96839544f34618830c2),(100,p 0x85f64c524b96839344f34518828c2),(244,p 0x85d64c524b94839344f34518828c2),(99,p 0x85d64c524b94839344f2c518828c2),(300,p 0x75964b524a9283913cd24418820c2),(191,p 0x6595ca524990838f34b24318818c2),(4,p 0x6595ca524990838f34b1c318818c2),(4,p 0x6595ca524890838f34b1c318818c2),(144,p 0x6595ca524890838f3491c318818c2),(78,p 0x657294a10840d2c91c318818c2),(27,p 0xcae529421081a59218c6)] ?_
  decide +kernel

theorem step4020 : Forces 17 181 10 [1,3,0,0,0,0,0,9,8,0,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(379,p 0x218616cc52462905d54cf34618830c2),(24,p 0x2185d64c5245a905554cf2c518828c2),(307,p 0x2185d64c5245a9055344d2c518828c2),(24,p 0x2185b64c5245a9055344d2c518828c2),(18,p 0x217d964b5245a905533cd2c518828c2),(247,p 0x216d95cb52452904d134d24418820c2),(6,p 0x216d95cb52452904cf34b1c318818c2),(102,p 0xdb2cae529244f3491c318818c2),(42,p 0xdb2baa52923cd2c91c318818c2),(12,p 0x36cae52943cd2c91c318818c2),(42,p 0xcae52943cd2c91c318818c2)] ?_
  decide +kernel

theorem step11883 : Forces 17 181 11 [1,3,0,0,0,0,0,0,8,9,0,0,0,6,5,2] [10] Required := by
  refine priced 282 [(4,p 0x21861356a18b4995d54cf34618830c2),(4,p 0x21861356a18b4975d544f34618830c2),(12,p 0x2185d356a18b49755344f34518828c2),(8,p 0x216d9316a16b4954d13cb24418820c2),(4,p 0xdb2c96b51144f3491c318818c2),(2,p 0x36c96b5913cd2c91c318818c2)] ?_
  decide +kernel

theorem step11884 : Forces 17 181 11 [1,3,10,0,0,0,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine collision 1 3 13 16 13 ?_
  decide +kernel

theorem step11885 : Forces 17 181 11 [1,3,0,10,0,0,0,0,8,9,0,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x10c2d98b50c5a4baa99e39482c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

end Pure17L181

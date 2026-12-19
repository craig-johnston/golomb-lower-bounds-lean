import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90514 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,12,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c9683954cf34618830c2),(4,p 0x861418b1ac50c624b96839544f34618830c2),(12,p 0x861398b1ac50c624b94839344f34518828c2),(8,p 0x42d98c58c628a9283913cb24418820c2),(4,p 0x1b64c62c890838f3491c318818c2),(2,p 0x1b318c10840d2c91c318818c2)] ?_
  decide +kernel

theorem step90515 : Forces 17 181 15 [1,3,14,0,0,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6084206962108)] ?_
  decide +kernel

theorem step113994 : Forces 17 181 16 [1,3,0,14,0,0,9,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41caa6394834618830c2),(4,p 0x430a0c58d62863125cb41caa2394834618830c2),(12,p 0x4309cc58d62863125ca41c9a2394834518828c2),(8,p 0x216cc62c631454941c89e294824418820c2),(4,p 0x36c98c59121071e314a1c318818c2),(2,p 0x36631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step113995 : Forces 17 181 16 [1,3,15,14,0,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x36631821081a294a)] ?_
  decide +kernel

theorem step144551 : Forces 17 181 17 [1,3,0,14,15,0,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144552 : Forces 17 181 17 [1,3,16,14,15,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167249 : Forces 17 181 18 [1,3,0,14,15,16,9,0,10,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167250 : Forces 17 181 18 [1,3,17,14,15,16,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167251 : Forces 17 181 18 [1,3,0,14,15,16,9,17,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10000 [(667,p 0x4309cc58c62863122c518828c2),(666,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step167252 : Forces 17 181 18 [1,3,0,14,15,16,9,0,10,12,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167253 : Forces 17 181 18 [1,3,0,14,15,16,9,0,10,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144553 : Forces 17 181 17 [1,3,0,14,15,16,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167250⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167252⟩, step167253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144554 : Forces 17 181 17 [1,3,0,14,15,0,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step167254 : Forces 17 181 18 [1,3,0,14,15,0,9,0,10,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step167255 : Forces 17 181 18 [1,3,17,14,15,0,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167256 : Forces 17 181 18 [1,3,0,14,15,17,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step167257 : Forces 17 181 18 [1,3,0,14,15,0,9,17,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step167258 : Forces 17 181 18 [1,3,0,14,15,0,9,0,10,12,8,16,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144555 : Forces 17 181 17 [1,3,0,14,15,0,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167255⟩, True.intro⟩, True.intro⟩, step167256⟩, True.intro⟩, step167257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144556 : Forces 17 181 17 [1,3,0,14,15,0,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step113996 : Forces 17 181 16 [1,3,0,14,15,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144552⟩, True.intro⟩, True.intro⟩, step144553⟩, True.intro⟩, step144554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144555⟩, step144556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144557 : Forces 17 181 17 [1,3,0,14,0,15,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144558 : Forces 17 181 17 [1,3,16,14,0,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144559 : Forces 17 181 17 [1,3,0,14,16,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step144560 : Forces 17 181 17 [1,3,0,14,0,15,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b20c50e624631031872a49483c718838c2),(3,p 0x10b66316318a1e294824418820c2),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step144561 : Forces 17 181 17 [1,3,0,14,0,15,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144562 : Forces 17 181 17 [1,3,0,14,0,15,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step113997 : Forces 17 181 16 [1,3,0,14,0,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144558⟩, True.intro⟩, step144559⟩, True.intro⟩, True.intro⟩, step144560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144561⟩, step144562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113998 : Forces 17 181 16 [1,3,0,14,0,0,9,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step113999 : Forces 17 181 16 [1,3,0,14,0,0,9,0,10,12,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(769,p 0x10a0d6106ac6b545cb41c9a239482c518828c2),(1026,p 0x21081a294a1c318818c2),(513,p 0x21081a294a)] ?_
  decide +kernel

theorem step114000 : Forces 17 181 16 [1,3,0,14,0,0,9,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(476,p 0x10a0c58d62863125ca41c99e39482c518828c2),(953,p 0x6cc62c631454941c89e294824418820c2),(1428,p 0x1a294a)] ?_
  decide +kernel

theorem step90516 : Forces 17 181 15 [1,3,0,14,0,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step113994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113995⟩, True.intro⟩, step113996⟩, step113997⟩, True.intro⟩, step113998⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113999⟩, step114000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114001 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114002 : Forces 17 181 16 [1,3,15,0,14,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c1084063182108)] ?_
  decide +kernel

theorem step144563 : Forces 17 181 17 [1,3,0,15,14,0,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144564 : Forces 17 181 17 [1,3,16,15,14,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144565 : Forces 17 181 17 [1,3,0,15,14,16,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step144566 : Forces 17 181 17 [1,3,0,15,14,0,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(909,p 0x4309cc58c62863124c831439882c518828c2),(152,p 0x216cc62c631444731431882c518828c2),(151,p 0x6d9318b1e318a1c318818c2)] ?_
  decide +kernel

theorem step167259 : Forces 17 181 18 [1,3,0,15,14,0,9,0,10,12,8,16,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x8506b0835635aa325a0e549314398834618830c2),(4,p 0x8506b0835635aa2e5a0e548314398834618830c2),(12,p 0x8506b0735635aa2e520e4c8314398834518828c2),(8,p 0x109ad615250722398a24418820c2),(4,p 0x1ad69121071e318a1c318818c2),(2,p 0x1ad688420318c1c318818c2)] ?_
  decide +kernel

theorem step167260 : Forces 17 181 18 [1,3,17,15,14,0,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 0 4 9 12 36 ?_
  decide +kernel

theorem step167261 : Forces 17 181 18 [1,3,0,15,14,17,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 3 6 8 12 46 ?_
  decide +kernel

theorem step167262 : Forces 17 181 18 [1,3,0,15,14,0,9,17,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 6 9 9 12 36 ?_
  decide +kernel

theorem step167263 : Forces 17 181 18 [1,3,0,15,14,0,9,0,10,12,8,16,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144567 : Forces 17 181 17 [1,3,0,15,14,0,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine splitGap ?_ step167259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167260⟩, True.intro⟩, True.intro⟩, step167261⟩, True.intro⟩, step167262⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144568 : Forces 17 181 17 [1,3,0,15,14,0,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114003 : Forces 17 181 16 [1,3,0,15,14,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144564⟩, True.intro⟩, True.intro⟩, step144565⟩, True.intro⟩, step144566⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144567⟩, step144568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144569 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144570 : Forces 17 181 17 [1,3,16,0,14,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144571 : Forces 17 181 17 [1,3,0,16,14,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 11 30 ?_
  decide +kernel

theorem step144572 : Forces 17 181 17 [1,3,0,0,14,15,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step144573 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144574 : Forces 17 181 17 [1,3,0,0,14,15,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114004 : Forces 17 181 16 [1,3,0,0,14,15,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144570⟩, step144571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144573⟩, step144574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114005 : Forces 17 181 16 [1,3,0,0,14,0,9,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step114006 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,12,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(318,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(159,p 0x6b5a21080c63091c318818c2),(635,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step114007 : Forces 17 181 16 [1,3,0,0,14,0,9,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90517 : Forces 17 181 15 [1,3,0,0,14,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114002⟩, step114003⟩, True.intro⟩, step114004⟩, True.intro⟩, step114005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114006⟩, step114007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114008 : Forces 17 181 16 [1,3,0,0,0,14,9,0,10,12,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41c520c4cf34618830c2),(4,p 0x430a0c58d62863125cb41c520c44f34618830c2),(12,p 0x4309cc58d62863125ca41c4a0c44f34518828c2),(8,p 0x216cc62c631454941c420c3cb24418820c2),(4,p 0x6d9318b22420e3491c318818c2),(2,p 0x6cc63042102c91c318818c2)] ?_
  decide +kernel

theorem step114009 : Forces 17 181 16 [1,3,15,0,0,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182108162108)] ?_
  decide +kernel

theorem step144575 : Forces 17 181 17 [1,3,0,15,0,14,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290626394834618830c2),(4,p 0x2185062c6b1431892e5a0e290622394834618830c2),(12,p 0x2184e62c6b1431892e520e250622394834518828c2),(8,p 0x10b66316318a2a4a0e21061e294824418820c2),(4,p 0xdb2631644841c314a1c318818c2),(2,p 0xd98c608420294a1c318818c2)] ?_
  decide +kernel

theorem step144576 : Forces 17 181 17 [1,3,16,15,0,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step144577 : Forces 17 181 17 [1,3,0,15,16,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 11 30 ?_
  decide +kernel

theorem step144578 : Forces 17 181 17 [1,3,0,15,0,14,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x861418b20c50e624631031872a49483c718838c2),(3,p 0x10b66316318a1e294824418820c2),(1,p 0xc630294a)] ?_
  decide +kernel

theorem step144579 : Forces 17 181 17 [1,3,0,15,0,14,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine priced 10003 [(488,p 0x10a0d6106ac835439a932620e2d062641483c618830c2),(1219,p 0x1ad688420294a1c318818c2)] ?_
  decide +kernel

theorem step144580 : Forces 17 181 17 [1,3,0,15,0,14,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 8 10 12 14 22 ?_
  decide +kernel

theorem step114010 : Forces 17 181 16 [1,3,0,15,0,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144576⟩, True.intro⟩, step144577⟩, True.intro⟩, True.intro⟩, step144578⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144579⟩, step144580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144581 : Forces 17 181 17 [1,3,0,0,15,14,9,0,10,12,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e290612828f34618830c2),(4,p 0x2185062c6b1431892e5a0e290610828f34618830c2),(12,p 0x2184e62c6b1431892e520e250610828f34518828c2),(8,p 0x85b318b18c515250710830b24418820c2),(4,p 0x1b64c62c89083891c318818c2),(2,p 0x1b318c1084091c318818c2)] ?_
  decide +kernel

theorem step144582 : Forces 17 181 17 [1,3,16,0,15,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 20 ?_
  decide +kernel

theorem step167264 : Forces 17 181 18 [1,3,0,16,15,14,9,0,10,12,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167265 : Forces 17 181 18 [1,3,17,16,15,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 20 ?_
  decide +kernel

theorem step167266 : Forces 17 181 18 [1,3,0,16,15,14,9,17,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x430a0c58d62863122c518828c2),(1905,p 0xeb263161c318818c2)] ?_
  decide +kernel

theorem step167267 : Forces 17 181 18 [1,3,0,16,15,14,9,0,10,12,8,17,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x8506b0835641aa1cd499310716830a41442083c718838c2),(769,p 0xd6b442101c318818c2)] ?_
  decide +kernel

theorem step167268 : Forces 17 181 18 [1,3,0,16,15,14,9,0,10,12,8,0,17,6,5,2] [] Required := by
  refine collision 8 11 12 16 30 ?_
  decide +kernel

theorem step144583 : Forces 17 181 17 [1,3,0,16,15,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167266⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167267⟩, step167268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144584 : Forces 17 181 17 [1,3,0,0,15,14,9,16,10,12,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step144585 : Forces 17 181 17 [1,3,0,0,15,14,9,0,10,12,8,16,0,6,5,2] [] Required := by
  refine priced 10004 [(488,p 0x10a0d6106ac83543da932620e2d061482913c718838c2),(732,p 0x35ad1084091c318818c2),(487,p 0x21081218c6),(488,p 0x2108)] ?_
  decide +kernel

theorem step144586 : Forces 17 181 17 [1,3,0,0,15,14,9,0,10,12,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114011 : Forces 17 181 16 [1,3,0,0,15,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144582⟩, step144583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144584⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144585⟩, step144586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114012 : Forces 17 181 16 [1,3,0,0,0,14,9,15,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(119,p 0x861418b20c50d62463104d134618830c2),(357,p 0x861418b1ac50c62463104d134618830c2),(476,p 0xfb263163491c318818c2),(953,p 0xeb263163491c318818c2)] ?_
  decide +kernel

theorem step114013 : Forces 17 181 16 [1,3,0,0,0,14,9,0,10,12,8,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step114014 : Forces 17 181 16 [1,3,0,0,0,14,9,0,10,12,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c520c44f2c518828c2),(833,p 0x19318b26420e34b1c318818c2),(1250,p 0x19318b22420e3491c318818c2)] ?_
  decide +kernel

theorem step90518 : Forces 17 181 15 [1,3,0,0,0,14,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114009⟩, step114010⟩, step114011⟩, True.intro⟩, True.intro⟩, step114012⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114013⟩, step114014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90519 : Forces 17 181 15 [1,3,0,0,0,0,9,14,10,12,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90520 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,12,8,14,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step90521 : Forces 17 181 15 [1,3,0,0,0,0,9,0,10,12,8,0,14,6,5,2] [] Required := by
  refine collision 9 11 12 14 20 ?_
  decide +kernel

theorem step71693 : Forces 17 181 14 [1,3,0,0,0,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90515⟩, step90516⟩, step90517⟩, step90518⟩, True.intro⟩, step90519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90520⟩, step90521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53636 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,12,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71693
  decide +kernel

theorem step53637 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,0,8,12,0,6,5,2] [] Required := by
  refine priced 25 [(2,p 0x8506b0835664c524b94839344f2c518828c2),(1,p 0x1ad697294912840f2c91c318818c2),(3,p 0x529421081a59218c6),(1,p 0x294a1a59218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step53638 : Forces 17 181 13 [1,3,0,0,0,0,9,0,10,0,8,0,12,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42831664b524b94839344f2c518828c2),(1,p 0x3663165ca524992838f34b24318818c2),(1,p 0x3263165ca524890838f3491c318818c2)] ?_
  decide +kernel

theorem step53639 : Forces 17 181 13 [1,3,0,0,0,0,9,0,0,10,8,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c9683954cf34618830c2),(4,p 0x10c28316358a32b96839544f34618830c2),(12,p 0x10c27316358a32b94839344f34518828c2),(8,p 0x10b66316318a2ea9283913cb24418820c2),(4,p 0x6d9318b2a890838f3491c318818c2),(2,p 0x6cc630990840d2c91c318818c2)] ?_
  decide +kernel

theorem step53640 : Forces 17 181 13 [1,3,12,0,0,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663184c84206962108)] ?_
  decide +kernel

end Pure17L181

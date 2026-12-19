import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step90530 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51964b41ca92628f34618830c2),(4,p 0x861418b1ac5195cb41ca90628f34618830c2),(12,p 0x861398b1ac5195ca41c990628f34518828c2),(8,p 0x85b318b18c51754941c88e628b24418820c2),(4,p 0x36c98c59544841c78c62891c318818c2),(2,p 0xd98c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step90531 : Forces 17 181 15 [1,3,14,0,12,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114043 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628cb25a0e549314398834618830c2),(4,p 0x430a0c58d628cae5a0e548314398834618830c2),(12,p 0x4309cc58d628cae520e4c8314398834518828c2),(8,p 0x216cc62c63145d5250722398a24418820c2),(4,p 0xdb2631655121071e318a1c318818c2),(2,p 0x3663184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step114044 : Forces 17 181 16 [1,3,15,14,12,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144641 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a32c96838a4184a0a34618830c2),(4,p 0x10c28316358a32b96838a418420a34618830c2),(12,p 0x10c27316358a32b948389418420a34518828c2),(8,p 0x85b318b18c51754941c420c24418820c2),(4,p 0x1b64c62caa2420e1c318818c2),(2,p 0x1b318c2642101c318818c2)] ?_
  decide +kernel

theorem step144642 : Forces 17 181 17 [1,3,16,14,12,15,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c264210)] ?_
  decide +kernel

theorem step167314 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167315 : Forces 17 181 18 [1,3,17,14,12,15,9,16,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167316 : Forces 17 181 18 [1,3,0,14,12,15,9,16,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167317 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167318 : Forces 17 181 18 [1,3,0,14,12,15,9,16,0,10,8,0,17,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10a0c58d628c96940b49c4a4c2c518828c2),(1111,p 0x19318b2a4a501c318818c2),(555,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step144643 : Forces 17 181 17 [1,3,0,14,12,15,9,16,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167316⟩, True.intro⟩, True.intro⟩, step167317⟩, step167318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144644 : Forces 17 181 17 [1,3,0,14,12,15,9,0,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144645 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144646 : Forces 17 181 17 [1,3,0,14,12,15,9,0,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114045 : Forces 17 181 16 [1,3,0,14,12,15,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144643⟩, step144644⟩, True.intro⟩, True.intro⟩, step144645⟩, step144646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144647 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144648 : Forces 17 181 17 [1,3,16,14,12,0,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167319 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167320 : Forces 17 181 18 [1,3,17,14,12,16,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167321 : Forces 17 181 18 [1,3,0,14,12,16,9,15,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 42 ?_
  decide +kernel

theorem step167322 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167323 : Forces 17 181 18 [1,3,0,14,12,16,9,15,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144649 : Forces 17 181 17 [1,3,0,14,12,16,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167321⟩, True.intro⟩, True.intro⟩, step167322⟩, step167323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144650 : Forces 17 181 17 [1,3,0,14,12,0,9,15,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 26 ?_
  decide +kernel

theorem step144651 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 24 ?_
  decide +kernel

theorem step144652 : Forces 17 181 17 [1,3,0,14,12,0,9,15,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x85062c731464b4a05a4e44831439882c518828c2),(2083,p 0x32631629291e318a1c318818c2)] ?_
  decide +kernel

theorem step114046 : Forces 17 181 16 [1,3,0,14,12,0,9,15,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144648⟩, True.intro⟩, True.intro⟩, step144649⟩, True.intro⟩, True.intro⟩, step144650⟩, True.intro⟩, True.intro⟩, step144651⟩, step144652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144653 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144654 : Forces 17 181 17 [1,3,16,14,12,0,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 8 11 33 ?_
  decide +kernel

theorem step144655 : Forces 17 181 17 [1,3,0,14,12,16,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144656 : Forces 17 181 17 [1,3,0,14,12,0,9,16,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 25 ?_
  decide +kernel

theorem step144657 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,10,8,16,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x8506b0835635aa2e5a0e4c8314398834518828c2),(435,p 0x42835839ab2e520e44731439882c518828c2),(1739,p 0x10840631818c6)] ?_
  decide +kernel

theorem step144658 : Forces 17 181 17 [1,3,0,14,12,0,9,0,15,10,8,0,16,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x85062c6b1431892e5a0e44831439882c518828c2),(1905,p 0xc98c59121071e318a1c318818c2)] ?_
  decide +kernel

theorem step114047 : Forces 17 181 16 [1,3,0,14,12,0,9,0,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144654⟩, True.intro⟩, True.intro⟩, step144655⟩, True.intro⟩, step144656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144657⟩, step144658⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114048 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10005 [(435,p 0x2141ac20d58d6a8cae5a0e4c8314398834618830c2),(435,p 0x10a0d60e6accae520e44831439882c518828c2),(869,p 0x990840631818c6),(435,p 0x4c8420318c)] ?_
  decide +kernel

theorem step114049 : Forces 17 181 16 [1,3,0,14,12,0,9,0,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 3 5 12 15 26 ?_
  decide +kernel

theorem step90532 : Forces 17 181 15 [1,3,0,14,12,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114044⟩, True.intro⟩, True.intro⟩, step114045⟩, True.intro⟩, step114046⟩, step114047⟩, True.intro⟩, True.intro⟩, step114048⟩, step114049⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90533 : Forces 17 181 15 [1,3,0,0,12,14,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x430a0c590628db25a0e2d061482913c718838c2),(513,p 0x1d318c2a890838b1c318818c2),(256,p 0x6cc63099084091c318818c2)] ?_
  decide +kernel

theorem step114050 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114051 : Forces 17 181 16 [1,3,15,0,12,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144659 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144660 : Forces 17 181 17 [1,3,16,15,12,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167324 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167325 : Forces 17 181 18 [1,3,17,15,12,16,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step167326 : Forces 17 181 18 [1,3,0,15,12,16,9,14,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 27 ?_
  decide +kernel

theorem step167327 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167328 : Forces 17 181 18 [1,3,0,15,12,16,9,14,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144661 : Forces 17 181 17 [1,3,0,15,12,16,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167326⟩, True.intro⟩, True.intro⟩, step167327⟩, step167328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167329 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167330 : Forces 17 181 18 [1,3,17,15,12,0,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 48 ?_
  decide +kernel

theorem step167331 : Forces 17 181 18 [1,3,0,15,12,17,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 26 ?_
  decide +kernel

theorem step167332 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,10,8,17,0,6,5,2] [] Required := by
  refine priced 9998 [(769,p 0x10a0d6106ac6b544c8314398834518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step167333 : Forces 17 181 18 [1,3,0,15,12,0,9,14,16,10,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144662 : Forces 17 181 17 [1,3,0,15,12,0,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167330⟩, True.intro⟩, True.intro⟩, step167331⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167332⟩, step167333⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144663 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144664 : Forces 17 181 17 [1,3,0,15,12,0,9,14,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114052 : Forces 17 181 16 [1,3,0,15,12,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144660⟩, True.intro⟩, True.intro⟩, step144661⟩, True.intro⟩, True.intro⟩, step144662⟩, True.intro⟩, True.intro⟩, step144663⟩, step144664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144665 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144666 : Forces 17 181 17 [1,3,16,0,12,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step167334 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167335 : Forces 17 181 18 [1,3,17,16,12,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 4 4 7 36 ?_
  decide +kernel

theorem step167336 : Forces 17 181 18 [1,3,0,16,12,15,9,14,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 27 ?_
  decide +kernel

theorem step167337 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167338 : Forces 17 181 18 [1,3,0,16,12,15,9,14,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144667 : Forces 17 181 17 [1,3,0,16,12,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167336⟩, True.intro⟩, True.intro⟩, step167337⟩, step167338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144668 : Forces 17 181 17 [1,3,0,0,12,15,9,14,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x430a0c5906286b12318818c3913c718838c2),(371,p 0x42c98c58b1c318818c2),(1111,p 0x3ac98c58b1c318818c2)] ?_
  decide +kernel

theorem step144669 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144670 : Forces 17 181 17 [1,3,0,0,12,15,9,14,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 15 27 ?_
  decide +kernel

theorem step114053 : Forces 17 181 16 [1,3,0,0,12,15,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144666⟩, step144667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144668⟩, True.intro⟩, True.intro⟩, step144669⟩, step144670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144671 : Forces 17 181 17 [1,3,0,0,12,0,9,14,15,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step144672 : Forces 17 181 17 [1,3,16,0,12,0,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step167339 : Forces 17 181 18 [1,3,0,16,12,0,9,14,15,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167340 : Forces 17 181 18 [1,3,17,16,12,0,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step167341 : Forces 17 181 18 [1,3,0,16,12,17,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step167342 : Forces 17 181 18 [1,3,0,16,12,0,9,14,15,10,8,17,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 25 ?_
  decide +kernel

theorem step167343 : Forces 17 181 18 [1,3,0,16,12,0,9,14,15,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 15 28 ?_
  decide +kernel

theorem step144673 : Forces 17 181 17 [1,3,0,16,12,0,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167340⟩, True.intro⟩, True.intro⟩, step167341⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167342⟩, step167343⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144674 : Forces 17 181 17 [1,3,0,0,12,16,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step144675 : Forces 17 181 17 [1,3,0,0,12,0,9,14,15,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x2141ac20d58d6a8990628f34518828c2),(715,p 0xd6b478c628b1c318818c2),(714,p 0x18c61218c6)] ?_
  decide +kernel

theorem step144676 : Forces 17 181 17 [1,3,0,0,12,0,9,14,15,10,8,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 16 29 ?_
  decide +kernel

theorem step114054 : Forces 17 181 16 [1,3,0,0,12,0,9,14,15,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144672⟩, step144673⟩, True.intro⟩, step144674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144675⟩, step144676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114055 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,8,15,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step114056 : Forces 17 181 16 [1,3,0,0,12,0,9,14,0,10,8,0,15,6,5,2] [] Required := by
  refine priced 10002 [(135,p 0x10a0c58e628c96940b49c992629134618830c2),(270,p 0x10a0c58d628c96940b49c990628f34518828c2),(271,p 0x109cc58c628b96940a49c890628f2c518828c2),(1081,p 0x3263165494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step90534 : Forces 17 181 15 [1,3,0,0,12,0,9,14,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114051⟩, step114052⟩, True.intro⟩, step114053⟩, True.intro⟩, True.intro⟩, step114054⟩, True.intro⟩, True.intro⟩, step114055⟩, step114056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114057 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step114058 : Forces 17 181 16 [1,3,15,0,12,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144677 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step144678 : Forces 17 181 17 [1,3,16,15,12,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x42c98c59321071e318a),(1,p 0x18c608420318c)] ?_
  decide +kernel

theorem step167344 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624c96838a4184a0a34618830c2),(4,p 0x861418b1ac50c624b96838a418420a34618830c2),(12,p 0x861398b1ac50c624b948389418420a34518828c2),(8,p 0x216cc62c631454941c420c24418820c2),(4,p 0x6d9318b22420e1c318818c2),(2,p 0x6cc63042101c318818c2)] ?_
  decide +kernel

theorem step167345 : Forces 17 181 18 [1,3,17,15,12,16,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step177509 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,10,8,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177510 : Forces 17 181 20 [1,3,19,15,12,16,9,17,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 5 7 11 49 ?_
  decide +kernel

theorem step177511 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,10,8,19,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step177512 : Forces 17 181 20 [1,3,0,15,12,16,9,17,14,10,8,0,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step175816 : Forces 17 181 19 [1,3,0,15,12,16,9,17,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177511⟩, step177512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167346 : Forces 17 181 18 [1,3,0,15,12,16,9,17,14,10,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step175816
  decide +kernel

theorem step167347 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167348 : Forces 17 181 18 [1,3,0,15,12,16,9,0,14,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 15 28 ?_
  decide +kernel

theorem step144679 : Forces 17 181 17 [1,3,0,15,12,16,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167347⟩, step167348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167349 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step167350 : Forces 17 181 18 [1,3,17,15,12,0,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 32 ?_
  decide +kernel

theorem step177513 : Forces 17 181 20 [1,3,0,15,12,17,9,16,14,10,8,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177514 : Forces 17 181 20 [1,3,19,15,12,17,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 5 6 10 49 ?_
  decide +kernel

theorem step177515 : Forces 17 181 20 [1,3,0,15,12,17,9,16,14,10,8,19,0,6,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step177516 : Forces 17 181 20 [1,3,0,15,12,17,9,16,14,10,8,0,19,6,5,2] [] Required := by
  refine collision 8 11 12 16 32 ?_
  decide +kernel

theorem step175817 : Forces 17 181 19 [1,3,0,15,12,17,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177515⟩, step177516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167351 : Forces 17 181 18 [1,3,0,15,12,17,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step175817
  decide +kernel

theorem step167352 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,10,8,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 25 ?_
  decide +kernel

theorem step167353 : Forces 17 181 18 [1,3,0,15,12,0,9,16,14,10,8,0,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step144680 : Forces 17 181 17 [1,3,0,15,12,0,9,16,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167350⟩, True.intro⟩, True.intro⟩, step167351⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167352⟩, step167353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144681 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,10,8,16,0,6,5,2] [] Required := by
  refine collision 8 10 10 12 24 ?_
  decide +kernel

theorem step144682 : Forces 17 181 17 [1,3,0,15,12,0,9,0,14,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 15 27 ?_
  decide +kernel

theorem step114059 : Forces 17 181 16 [1,3,0,15,12,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144678⟩, True.intro⟩, True.intro⟩, step144679⟩, True.intro⟩, step144680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144681⟩, step144682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114060 : Forces 17 181 16 [1,3,0,0,12,15,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step114061 : Forces 17 181 16 [1,3,0,0,12,0,9,15,14,10,8,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step114062 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,8,15,0,6,5,2] [] Required := by
  refine priced 9999 [(317,p 0x2141ac20d5906a8735264c41cb9462913c718838c2),(318,p 0x10a0d6106ac6b545cb41c990628f2c518828c2),(159,p 0x6b5a21080c63091c318818c2),(635,p 0x21080c63091c318818c2)] ?_
  decide +kernel

theorem step114063 : Forces 17 181 16 [1,3,0,0,12,0,9,0,14,10,8,0,15,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x10a0c58e62863125cb41c990628f2c518828c2),(1250,p 0x3263164c841c78c628b1c318818c2),(833,p 0x32631644841c78c62891c318818c2)] ?_
  decide +kernel

theorem step90535 : Forces 17 181 15 [1,3,0,0,12,0,9,0,14,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114058⟩, step114059⟩, True.intro⟩, step114060⟩, True.intro⟩, step114061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114062⟩, step114063⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90536 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10003 [(333,p 0x42835841ab20d51b64c41ca9262913c718838c2),(334,p 0x42835841ab1ad5195cb41c990628f2c518828c2),(500,p 0x1321080c63091c318818c2),(500,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step90537 : Forces 17 181 15 [1,3,0,0,12,0,9,0,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 10004 [(505,p 0x21418b1cc5195cb41ca90628f34618830c2),(152,p 0x21398b1ac5195cb41c990628f2c518828c2),(101,p 0x1f358b18c5175ca41c88e628d2c518828c2),(454,p 0x18c6154c841c78c628b1c318818c2),(101,p 0x18c61321080c63091c318818c2)] ?_
  decide +kernel

theorem step71695 : Forces 17 181 14 [1,3,0,0,12,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90531⟩, step90532⟩, True.intro⟩, step90533⟩, True.intro⟩, step90534⟩, step90535⟩, True.intro⟩, True.intro⟩, step90536⟩, step90537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53642 : Forces 17 181 13 [1,3,0,0,12,0,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71695
  decide +kernel

theorem step53643 : Forces 17 181 13 [1,3,0,0,0,12,9,0,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 10004 [(217,p 0x861418b20c51b64b41c5a0c4d13c718838c2),(218,p 0x861418b20c51b64b41c5a0c4d13c618830c2),(435,p 0x85b318b18c51754941c420c3cd24418820c2),(434,p 0x1b318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step90538 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,8,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931281693954cf34618830c2),(4,p 0x861418b1ac5192d2816939544f34618830c2),(12,p 0x861398b1ac5192d2814939344f34518828c2),(8,p 0x85b318b18c51729281293913cb24418820c2),(4,p 0x6d9318b14948f3491c318818c2),(2,p 0x1b318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step90539 : Forces 17 181 15 [1,3,14,0,0,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step114064 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49caa6394834618830c2),(4,p 0x430a0c58d628c96940b49caa2394834618830c2),(12,p 0x4309cc58d628c96940a49c9a2394834518828c2),(8,p 0x42d98c58c628b94940949c89e294824418820c2),(4,p 0xdb2631629291e314a1c318818c2),(2,p 0x36631825291a294a1c318818c2)] ?_
  decide +kernel

theorem step114065 : Forces 17 181 16 [1,3,15,14,0,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144683 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144684 : Forces 17 181 17 [1,3,16,14,15,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167354 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167355 : Forces 17 181 18 [1,3,17,14,15,16,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167356 : Forces 17 181 18 [1,3,0,14,15,16,9,12,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 3 5 7 9 29 ?_
  decide +kernel

theorem step167357 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167358 : Forces 17 181 18 [1,3,0,14,15,16,9,12,0,10,8,0,17,6,5,2] [] Required := by
  refine priced 10005 [(556,p 0x10a0c58d628c96940b49c4a4c2c518828c2),(1111,p 0x19318b2a4a501c318818c2),(555,p 0xc6304a521c318818c2)] ?_
  decide +kernel

theorem step144685 : Forces 17 181 17 [1,3,0,14,15,16,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167355⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167356⟩, True.intro⟩, True.intro⟩, step167357⟩, step167358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144686 : Forces 17 181 17 [1,3,0,14,15,0,9,12,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144687 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144688 : Forces 17 181 17 [1,3,0,14,15,0,9,12,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114066 : Forces 17 181 16 [1,3,0,14,15,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144684⟩, True.intro⟩, True.intro⟩, step144685⟩, True.intro⟩, True.intro⟩, step144686⟩, True.intro⟩, True.intro⟩, step144687⟩, step144688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144689 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step144690 : Forces 17 181 17 [1,3,16,14,0,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step167359 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167360 : Forces 17 181 18 [1,3,17,14,16,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167361 : Forces 17 181 18 [1,3,0,14,16,15,9,12,17,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x10c28316418a1ac48c620630e3c718838c2),(741,p 0x216cc62c631424418820c2)] ?_
  decide +kernel

theorem step167362 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 9997 [(588,p 0x42835841ab20d519312816938a4984a4a34618830c2),(588,p 0xd6b44a521c318818c2),(1177,p 0x94a418c6)] ?_
  decide +kernel

theorem step167363 : Forces 17 181 18 [1,3,0,14,16,15,9,12,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144691 : Forces 17 181 17 [1,3,0,14,16,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167360⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167361⟩, True.intro⟩, True.intro⟩, step167362⟩, step167363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144692 : Forces 17 181 17 [1,3,0,14,0,15,9,12,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 9996 [(370,p 0x861418b20c50d624631031872641483c718838c2),(371,p 0x10b66316318a1e314824418820c2),(370,p 0x10b66316318a1e294824418820c2)] ?_
  decide +kernel

theorem step144693 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144694 : Forces 17 181 17 [1,3,0,14,0,15,9,12,0,10,8,0,16,6,5,2] [] Required := by
  refine priced 6 [(1,p 0x3a6b16318a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step114067 : Forces 17 181 16 [1,3,0,14,0,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144690⟩, True.intro⟩, step144691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144692⟩, True.intro⟩, True.intro⟩, step144693⟩, step144694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114068 : Forces 17 181 16 [1,3,0,14,0,0,9,12,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x10c28316398a18c48c620aa239482c518828c2),(641,p 0x42d98c58c62889e294824418820c2),(513,p 0x318c1a294a)] ?_
  decide +kernel

theorem step114069 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 10003 [(741,p 0x2141ac20d58d6a8c96940b49c9a2394834518828c2),(370,p 0x6b5a25291e294a1c318818c2),(1482,p 0x4a5234529418c6)] ?_
  decide +kernel

theorem step114070 : Forces 17 181 16 [1,3,0,14,0,0,9,12,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90540 : Forces 17 181 15 [1,3,0,14,0,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114065⟩, True.intro⟩, step114066⟩, step114067⟩, True.intro⟩, True.intro⟩, step114068⟩, True.intro⟩, True.intro⟩, step114069⟩, step114070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114071 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,10,8,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step114072 : Forces 17 181 16 [1,3,15,0,14,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step144695 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step144696 : Forces 17 181 17 [1,3,16,15,14,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step167364 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167365 : Forces 17 181 18 [1,3,17,15,14,16,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167366 : Forces 17 181 18 [1,3,0,15,14,16,9,12,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 39 ?_
  decide +kernel

theorem step167367 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,10,8,17,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step167368 : Forces 17 181 18 [1,3,0,15,14,16,9,12,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 16 30 ?_
  decide +kernel

theorem step144697 : Forces 17 181 17 [1,3,0,15,14,16,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167366⟩, True.intro⟩, True.intro⟩, step167367⟩, step167368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144698 : Forces 17 181 17 [1,3,0,15,14,0,9,12,16,10,8,0,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x430a0c58d62863124c831439882c518828c2),(4,p 0x10b66316318a22398a24418820c2),(4,p 0xc630318c)] ?_
  decide +kernel

theorem step144699 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,10,8,16,0,6,5,2] [] Required := by
  refine priced 9999 [(714,p 0x10a0d6106ac6b5464b4a05a4e4c831439882c518828c2),(715,p 0x1ad6894a4318c1c318818c2),(1428,p 0x12948631818c6)] ?_
  decide +kernel

theorem step144700 : Forces 17 181 17 [1,3,0,15,14,0,9,12,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 3 5 12 16 29 ?_
  decide +kernel

theorem step114073 : Forces 17 181 16 [1,3,0,15,14,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144696⟩, True.intro⟩, True.intro⟩, step144697⟩, True.intro⟩, True.intro⟩, step144698⟩, True.intro⟩, True.intro⟩, step144699⟩, step144700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144701 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,10,8,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step144702 : Forces 17 181 17 [1,3,16,0,14,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step167369 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,10,8,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step167370 : Forces 17 181 18 [1,3,17,16,14,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step167371 : Forces 17 181 18 [1,3,0,16,14,15,9,12,17,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 6 7 9 29 ?_
  decide +kernel

theorem step167372 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,10,8,17,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x42835841ab20d519312816938a4984a4a3c618830c2),(2,p 0x94a418c6)] ?_
  decide +kernel

theorem step167373 : Forces 17 181 18 [1,3,0,16,14,15,9,12,0,10,8,0,17,6,5,2] [] Required := by
  refine collision 3 5 12 16 30 ?_
  decide +kernel

theorem step144703 : Forces 17 181 17 [1,3,0,16,14,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step167369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167370⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167371⟩, True.intro⟩, True.intro⟩, step167372⟩, step167373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144704 : Forces 17 181 17 [1,3,0,0,14,15,9,12,16,10,8,0,0,6,5,2] [] Required := by
  refine collision 4 7 7 10 38 ?_
  decide +kernel

theorem step144705 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,10,8,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step144706 : Forces 17 181 17 [1,3,0,0,14,15,9,12,0,10,8,0,16,6,5,2] [] Required := by
  refine collision 4 6 12 16 29 ?_
  decide +kernel

theorem step114074 : Forces 17 181 16 [1,3,0,0,14,15,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step144701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144702⟩, step144703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144704⟩, True.intro⟩, True.intro⟩, step144705⟩, step144706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114075 : Forces 17 181 16 [1,3,0,0,14,0,9,12,15,10,8,0,0,6,5,2] [] Required := by
  refine priced 10002 [(741,p 0x861398b1ac50c624990628f2c518828c2),(740,p 0x1d64c62c78c628b1c318818c2),(371,p 0x1b318c0c63091c318818c2),(741,p 0x63182108)] ?_
  decide +kernel

theorem step114076 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,10,8,15,0,6,5,2] [] Required := by
  refine priced 33 [(2,p 0x2141ac20d58e6a8c98940b49c990628f2c518828c2),(5,p 0x6b5a25290c63091c318818c2),(4,p 0x94a42108)] ?_
  decide +kernel

theorem step114077 : Forces 17 181 16 [1,3,0,0,14,0,9,12,0,10,8,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 14 21 ?_
  decide +kernel

theorem step90541 : Forces 17 181 15 [1,3,0,0,14,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step114071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114072⟩, step114073⟩, True.intro⟩, step114074⟩, True.intro⟩, True.intro⟩, step114075⟩, True.intro⟩, True.intro⟩, step114076⟩, step114077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90542 : Forces 17 181 15 [1,3,0,0,0,14,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine priced 9999 [(444,p 0x430a0c590628c98940b49c5a4c4d134618830c2),(445,p 0x216cc62c63145ca4a04a4e3cd24418820c2),(667,p 0x6cc6304a522c91c318818c2),(444,p 0x162108)] ?_
  decide +kernel

theorem step90543 : Forces 17 181 15 [1,3,0,0,0,0,9,12,14,10,8,0,0,6,5,2] [] Required := by
  refine priced 4998 [(128,p 0x2185062c7314318918c41544f2c518828c2),(641,p 0x85b318b18c5113cb24418820c2),(513,p 0xc6306962108)] ?_
  decide +kernel

theorem step90544 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,8,14,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816939544f2c518828c2),(666,p 0x35ad12948d2c91c318818c2),(667,p 0x12948d2c91c318818c2),(2000,p 0x6962108)] ?_
  decide +kernel

theorem step90545 : Forces 17 181 15 [1,3,0,0,0,0,9,12,0,10,8,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931281693954512c518828c2),(1482,p 0x64c62ca92940f34b1c318818c2),(741,p 0x318c12948d2c91c318818c2)] ?_
  decide +kernel

theorem step71696 : Forces 17 181 14 [1,3,0,0,0,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step90538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90539⟩, step90540⟩, step90541⟩, step90542⟩, True.intro⟩, True.intro⟩, step90543⟩, True.intro⟩, True.intro⟩, step90544⟩, step90545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53644 : Forces 17 181 13 [1,3,0,0,0,0,9,12,0,10,8,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71696
  decide +kernel

end Pure17L181

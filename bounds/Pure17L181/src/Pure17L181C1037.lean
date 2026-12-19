import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step89466 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282ea92628f34618830c2),(4,p 0x861418b1ac5192d282ea90628f34618830c2),(12,p 0x861398b1ac5192d282a990628f34518828c2),(8,p 0x85b318b18c51729282688e628b24418820c2),(4,p 0xdb2631629292278c62891c318818c2),(2,p 0xd98c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step89467 : Forces 17 181 15 [1,3,14,0,9,0,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step89468 : Forces 17 181 15 [1,3,0,14,9,0,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x430a0c590628c989417549314418834618830c2),(1,p 0x430a0c58e628c989417549314418834618830c2),(2,p 0x42e98c58c628b96941344731431882c518828c2)] ?_
  decide +kernel

theorem step111614 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step111615 : Forces 17 181 16 [1,3,15,0,9,14,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141017 : Forces 17 181 17 [1,3,0,15,9,14,0,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c834618830c2),(4,p 0x2185062c6b1464b4a0b94730839439c834618830c2),(12,p 0x2184e62c6b1464b4a0a92730839439c834518828c2),(8,p 0x10b66316318a2e52504c839839ca24418820c2),(4,p 0xdb2631629292239cc1c318818c2),(2,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step141018 : Forces 17 181 17 [1,3,16,15,9,14,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a0b94730939439c8),(4,p 0x2185062c6b1464b4a0b94730839439c8),(12,p 0x2184e62c6b1464b4a0a92730839439c8),(8,p 0x10b66316318a2e52504c839839ca),(4,p 0xdb2631629292239cc),(2,p 0xd98c6094a439ce)] ?_
  decide +kernel

theorem step164274 : Forces 17 181 18 [1,3,0,15,9,14,16,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164275 : Forces 17 181 18 [1,3,17,15,9,14,16,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a),(4,p 0x430a0c58d628c96940b49c524c),(12,p 0x4309cc58d628c96940a49c4a4c),(8,p 0x216cc62c63145ca4a04a4e),(4,p 0x1b64c62c5252),(2,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step177317 : Forces 17 181 20 [1,3,0,15,9,14,16,12,17,8,10,0,0,6,5,2] [19] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624631034618830c2),(4,p 0x430a0c58d628631234618830c2),(12,p 0x4309cc58d628631234518828c2),(8,p 0x216cc62c631424418820c2),(4,p 0xdb263161c318818c2),(2,p 0x3663181c318818c2)] ?_
  decide +kernel

theorem step177318 : Forces 17 181 20 [1,3,19,15,9,14,16,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 5 7 11 47 ?_
  decide +kernel

theorem step177319 : Forces 17 181 20 [1,3,0,15,9,14,16,12,17,8,10,19,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 29 ?_
  decide +kernel

theorem step177320 : Forces 17 181 20 [1,3,0,15,9,14,16,12,17,8,10,0,19,6,5,2] [] Required := by
  refine collision 5 7 12 15 30 ?_
  decide +kernel

theorem step174605 : Forces 17 181 19 [1,3,0,15,9,14,16,12,17,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step177317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177319⟩, step177320⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164276 : Forces 17 181 18 [1,3,0,15,9,14,16,12,17,8,10,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step174605
  decide +kernel

theorem step164277 : Forces 17 181 18 [1,3,0,15,9,14,16,12,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x42835841ab1cd519312816938a4984a4a34618830c2),(666,p 0xd6b44a521c318818c2)] ?_
  decide +kernel

theorem step164278 : Forces 17 181 18 [1,3,0,15,9,14,16,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step141019 : Forces 17 181 17 [1,3,0,15,9,14,16,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164275⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164276⟩, True.intro⟩, True.intro⟩, step164277⟩, step164278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141020 : Forces 17 181 17 [1,3,0,15,9,14,0,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step141021 : Forces 17 181 17 [1,3,0,15,9,14,0,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x10a0d6106ac735464c4a0b92730839441c834618830c2),(1429,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step141022 : Forces 17 181 17 [1,3,0,15,9,14,0,12,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 9996 [(333,p 0x85062c83146cc4a0b94730939441c834618830c2),(1000,p 0xc98c59525282239cc1c318818c2),(1000,p 0xc98c58a4a441ce1c318818c2)] ?_
  decide +kernel

theorem step111616 : Forces 17 181 16 [1,3,0,15,9,14,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141019⟩, True.intro⟩, step141020⟩, True.intro⟩, True.intro⟩, step141021⟩, step141022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141023 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step141024 : Forces 17 181 17 [1,3,16,0,9,14,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step164279 : Forces 17 181 18 [1,3,0,16,9,14,15,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164280 : Forces 17 181 18 [1,3,17,16,9,14,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step164281 : Forces 17 181 18 [1,3,0,16,9,14,15,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164282 : Forces 17 181 18 [1,3,0,16,9,14,15,12,0,8,10,17,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 27 ?_
  decide +kernel

theorem step164283 : Forces 17 181 18 [1,3,0,16,9,14,15,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 4 6 12 14 23 ?_
  decide +kernel

theorem step141025 : Forces 17 181 17 [1,3,0,16,9,14,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164281⟩, True.intro⟩, True.intro⟩, step164282⟩, step164283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141026 : Forces 17 181 17 [1,3,0,0,9,14,15,12,16,8,10,0,0,6,5,2] [] Required := by
  refine priced 10005 [(417,p 0x2185062c8314318918c41134618830c2),(1250,p 0x3ac98c58b1c318818c2),(416,p 0xe98c60b1c318818c2)] ?_
  decide +kernel

theorem step141027 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,10,16,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(334,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step141028 : Forces 17 181 17 [1,3,0,0,9,14,15,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111617 : Forces 17 181 16 [1,3,0,0,9,14,15,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141024⟩, step141025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141026⟩, True.intro⟩, True.intro⟩, step141027⟩, step141028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111618 : Forces 17 181 16 [1,3,0,0,9,14,0,12,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step111619 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step111620 : Forces 17 181 16 [1,3,0,0,9,14,0,12,0,8,10,0,15,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x10a0c590628c98941728e612729134618830c2),(769,p 0x63185494a088e730b1c318818c2),(513,p 0x631825290e73891c318818c2)] ?_
  decide +kernel

theorem step89469 : Forces 17 181 15 [1,3,0,0,9,14,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111615⟩, step111616⟩, True.intro⟩, True.intro⟩, step111617⟩, True.intro⟩, step111618⟩, True.intro⟩, True.intro⟩, step111619⟩, step111620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111621 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49ca92628f34618830c2),(4,p 0x430a0c58d628c96940b49ca90628f34618830c2),(12,p 0x4309cc58d628c96940a49c990628f34518828c2),(8,p 0x42d98c58c628b94940949c88e628b24418820c2),(4,p 0x36c98c58a4a478c62891c318818c2),(2,p 0x36631825290c63091c318818c2)] ?_
  decide +kernel

theorem step111622 : Forces 17 181 16 [1,3,15,0,9,0,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141029 : Forces 17 181 17 [1,3,0,15,9,0,14,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e549314398834618830c2),(4,p 0x2185062c6b1464b4a05a4e548314398834618830c2),(12,p 0x2184e62c6b1464b4a0524e4c8314398834518828c2),(8,p 0x10b66316318a2e5250252722398a24418820c2),(4,p 0xdb2631629291e318a1c318818c2),(2,p 0xd98c6094a4318c1c318818c2)] ?_
  decide +kernel

theorem step141030 : Forces 17 181 17 [1,3,16,15,9,0,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4318c)] ?_
  decide +kernel

theorem step164284 : Forces 17 181 18 [1,3,0,15,9,16,14,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164285 : Forces 17 181 18 [1,3,17,15,9,16,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step164286 : Forces 17 181 18 [1,3,0,15,9,16,14,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step164287 : Forces 17 181 18 [1,3,0,15,9,16,14,12,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step164288 : Forces 17 181 18 [1,3,0,15,9,16,14,12,0,8,10,0,17,6,5,2] [] Required := by
  refine collision 5 7 12 16 30 ?_
  decide +kernel

theorem step141031 : Forces 17 181 17 [1,3,0,15,9,16,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164286⟩, True.intro⟩, True.intro⟩, step164287⟩, step164288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141032 : Forces 17 181 17 [1,3,0,15,9,0,14,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step141033 : Forces 17 181 17 [1,3,0,15,9,0,14,12,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141034 : Forces 17 181 17 [1,3,0,15,9,0,14,12,0,8,10,0,16,6,5,2] [] Required := by
  refine priced 10003 [(267,p 0x85062c831464c4a05a4e549314418834618830c2),(533,p 0x84e62c63145cb4a0524e44831431882c518828c2),(667,p 0x18c61525281a318a1c318818c2)] ?_
  decide +kernel

theorem step111623 : Forces 17 181 16 [1,3,0,15,9,0,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141030⟩, True.intro⟩, True.intro⟩, step141031⟩, True.intro⟩, True.intro⟩, step141032⟩, True.intro⟩, True.intro⟩, step141033⟩, step141034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141035 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292612928f34618830c2),(4,p 0x10c28316358a325a502d2714930f34618830c2),(12,p 0x10c27316358a325a50292712930f34518828c2),(8,p 0x85b318b18c517292812938b24418820c2),(4,p 0x6d9318b1494891c318818c2),(2,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step141036 : Forces 17 181 17 [1,3,16,0,9,15,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a42108)] ?_
  decide +kernel

theorem step164289 : Forces 17 181 18 [1,3,0,16,9,15,14,12,0,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac519312816938a4984a4a34618830c2),(4,p 0x430a0c58d628c96940b49c524c34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c34518828c2),(8,p 0x216cc62c63145ca4a04a4e24418820c2),(4,p 0x1b64c62c52521c318818c2),(2,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step164290 : Forces 17 181 18 [1,3,17,16,9,15,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a52)] ?_
  decide +kernel

theorem step164291 : Forces 17 181 18 [1,3,0,16,9,15,14,12,17,8,10,0,0,6,5,2] [] Required := by
  refine collision 3 5 8 10 25 ?_
  decide +kernel

theorem step164292 : Forces 17 181 18 [1,3,0,16,9,15,14,12,0,8,10,17,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x2141ac20d58e6a8c98940b49c524c34618830c2),(715,p 0x94a418c6)] ?_
  decide +kernel

theorem step164293 : Forces 17 181 18 [1,3,0,16,9,15,14,12,0,8,10,0,17,6,5,2] [] Required := by
  refine priced 10007 [(455,p 0x10a0c590628c98940b49c524c34618830c2),(1136,p 0x19318b2a4a5024318818c2)] ?_
  decide +kernel

theorem step141037 : Forces 17 181 17 [1,3,0,16,9,15,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164291⟩, True.intro⟩, True.intro⟩, step164292⟩, step164293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141038 : Forces 17 181 17 [1,3,0,0,9,15,14,12,16,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step141039 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141040 : Forces 17 181 17 [1,3,0,0,9,15,14,12,0,8,10,0,16,6,5,2] [] Required := by
  refine collision 5 7 12 16 29 ?_
  decide +kernel

theorem step111624 : Forces 17 181 16 [1,3,0,0,9,15,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141036⟩, step141037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141038⟩, True.intro⟩, True.intro⟩, step141039⟩, step141040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141041 : Forces 17 181 17 [1,3,0,0,9,0,14,12,15,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x10c28316358a18c48c620a92628f34618830c2),(4,p 0x861418b1ac50c624a90628f34618830c2),(12,p 0x861398b1ac50c624990628f34518828c2),(8,p 0x42d98c58c62888e628b24418820c2),(4,p 0x1b64c62c78c62891c318818c2),(2,p 0x1b318c0c63091c318818c2)] ?_
  decide +kernel

theorem step141042 : Forces 17 181 17 [1,3,16,0,9,0,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6063182108)] ?_
  decide +kernel

theorem step164294 : Forces 17 181 18 [1,3,0,16,9,0,14,12,15,8,10,0,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c6246310549314398834618830c2),(4,p 0x430a0c58d6286312548314398834618830c2),(12,p 0x4309cc58d62863124c8314398834518828c2),(8,p 0x10b66316318a22398a24418820c2),(4,p 0x6d9318b1e318a1c318818c2),(2,p 0x6cc630318c1c318818c2)] ?_
  decide +kernel

theorem step164295 : Forces 17 181 18 [1,3,17,16,9,0,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 2 4 8 11 33 ?_
  decide +kernel

theorem step164296 : Forces 17 181 18 [1,3,0,16,9,17,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine collision 4 6 6 8 26 ?_
  decide +kernel

theorem step164297 : Forces 17 181 18 [1,3,0,16,9,0,14,12,15,8,10,17,0,6,5,2] [] Required := by
  refine collision 7 9 10 12 27 ?_
  decide +kernel

theorem step164298 : Forces 17 181 18 [1,3,0,16,9,0,14,12,15,8,10,0,17,6,5,2] [] Required := by
  refine collision 8 10 12 14 23 ?_
  decide +kernel

theorem step141043 : Forces 17 181 17 [1,3,0,16,9,0,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step164294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164295⟩, True.intro⟩, True.intro⟩, step164296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164297⟩, step164298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141044 : Forces 17 181 17 [1,3,0,0,9,16,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine priced 10005 [(417,p 0x2185062c8314318918c41134618830c2),(1250,p 0x3ac98c58b1c318818c2),(416,p 0xe98c60b1c318818c2)] ?_
  decide +kernel

theorem step141045 : Forces 17 181 17 [1,3,0,0,9,0,14,12,15,8,10,16,0,6,5,2] [] Required := by
  refine collision 6 8 10 12 26 ?_
  decide +kernel

theorem step141046 : Forces 17 181 17 [1,3,0,0,9,0,14,12,15,8,10,0,16,6,5,2] [] Required := by
  refine collision 7 9 12 15 27 ?_
  decide +kernel

theorem step111625 : Forces 17 181 16 [1,3,0,0,9,0,14,12,15,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141042⟩, step141043⟩, True.intro⟩, step141044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141045⟩, step141046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111626 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,10,15,0,6,5,2] [] Required := by
  refine priced 10004 [(328,p 0x2141ac20d58f6a8c98940b49ca92629134618830c2),(328,p 0x2141ac20d58e6a8c98940b49c990628f34618830c2),(492,p 0x6b5a25290c63091c318818c2),(655,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step111627 : Forces 17 181 16 [1,3,0,0,9,0,14,12,0,8,10,0,15,6,5,2] [] Required := by
  refine collision 6 8 12 15 26 ?_
  decide +kernel

theorem step89470 : Forces 17 181 15 [1,3,0,0,9,0,14,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111622⟩, step111623⟩, True.intro⟩, step111624⟩, True.intro⟩, True.intro⟩, step111625⟩, True.intro⟩, True.intro⟩, step111626⟩, step111627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89471 : Forces 17 181 15 [1,3,0,0,9,0,0,12,14,8,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step89472 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,10,14,0,6,5,2] [] Required := by
  refine priced 10000 [(256,p 0x42835841ab20d51931282ea92629134618830c2),(257,p 0x42835841ab1cd51931282ea92629134618830c2),(256,p 0x2141ac1ad5992d282a890628d2c518828c2),(513,p 0x94a478c63091c318818c2)] ?_
  decide +kernel

theorem step89473 : Forces 17 181 15 [1,3,0,0,9,0,0,12,0,8,10,0,14,6,5,2] [] Required := by
  refine priced 9999 [(370,p 0x21418b20c51931282ea92629134618830c2),(371,p 0x21358b18c5172d282a890628d2c518828c2),(555,p 0x18c61525282278c628b1c318818c2),(185,p 0x18c6094a478c63091c318818c2)] ?_
  decide +kernel

theorem step71562 : Forces 17 181 14 [1,3,0,0,9,0,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89467⟩, step89468⟩, True.intro⟩, step89469⟩, step89470⟩, True.intro⟩, step89471⟩, True.intro⟩, True.intro⟩, step89472⟩, step89473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53221 : Forces 17 181 13 [1,3,0,0,9,0,0,12,0,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71562
  decide +kernel

theorem step89474 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,10,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac50c624caea92628f34618830c2),(4,p 0x861418b1ac50c624baea90628f34618830c2),(12,p 0x861398b1ac50c624baa990628f34518828c2),(8,p 0x42d98c58c628aa688e628b24418820c2),(4,p 0x1b64c62c8a278c62891c318818c2),(2,p 0x1b318c2278c63091c318818c2)] ?_
  decide +kernel

theorem step89475 : Forces 17 181 15 [1,3,14,0,9,0,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step89476 : Forces 17 181 15 [1,3,0,14,9,0,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 9996 [(208,p 0x430a0c5906286b12657549314418834618830c2),(625,p 0x4309ac58c62863125d544731439882c518828c2),(209,p 0x1d318c2279a318a1c318818c2),(416,p 0x1b318c2279a318a1c318818c2),(1250,p 0x89e318c)] ?_
  decide +kernel

theorem step89477 : Forces 17 181 15 [1,3,0,0,9,14,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(294,p 0x430a0c5906286b126572ce61472913c618830c2),(98,p 0x430a0c5906286b1265728e612729134618830c2),(1079,p 0x759318b2678e730b1c318818c2),(588,p 0x74c63098e738b1c318818c2),(196,p 0x631844739c2108),(686,p 0x739c2108)] ?_
  decide +kernel

theorem step111628 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,10,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628631264b41ca92628f34618830c2),(4,p 0x430a0c58d62863125cb41ca90628f34618830c2),(12,p 0x4309cc58d62863125ca41c990628f34518828c2),(8,p 0x216cc62c631454941c88e628b24418820c2),(4,p 0xdb2631644841c78c62891c318818c2),(2,p 0x36631821080c63091c318818c2)] ?_
  decide +kernel

theorem step111629 : Forces 17 181 16 [1,3,15,0,9,0,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step141047 : Forces 17 181 17 [1,3,0,15,9,0,14,0,12,8,10,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b143189325a0e549314398834618830c2),(4,p 0x2185062c6b1431892e5a0e548314398834618830c2),(12,p 0x2184e62c6b1431892e520e4c8314398834518828c2),(8,p 0x85b318b18c515250722398a24418820c2),(4,p 0x36c98c59121071e318a1c318818c2),(2,p 0xd98c608420318c1c318818c2)] ?_
  decide +kernel

theorem step141048 : Forces 17 181 17 [1,3,16,15,9,0,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step141049 : Forces 17 181 17 [1,3,0,15,9,16,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine collision 5 7 8 11 30 ?_
  decide +kernel

theorem step141050 : Forces 17 181 17 [1,3,0,15,9,0,14,16,12,8,10,0,0,6,5,2] [] Required := by
  refine collision 6 8 8 11 30 ?_
  decide +kernel

theorem step141051 : Forces 17 181 17 [1,3,0,15,9,0,14,0,12,8,10,16,0,6,5,2] [] Required := by
  refine priced 9997 [(357,p 0x10a0d6106ac835435a9325a0e549314418834618830c2),(357,p 0x42835839ab2e520e44731439882c518828c2),(357,p 0x6b5a21081a318a1c318818c2),(1429,p 0x10840631818c6)] ?_
  decide +kernel

theorem step141052 : Forces 17 181 17 [1,3,0,15,9,0,14,0,12,8,10,0,16,6,5,2] [] Required := by
  refine priced 9999 [(128,p 0x85062c83143989325a0e549314418834618830c2),(385,p 0x84e62c6b1431892e520e44731439882c518828c2),(1666,p 0xc98c59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111630 : Forces 17 181 16 [1,3,0,15,9,0,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step141047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141048⟩, True.intro⟩, True.intro⟩, step141049⟩, True.intro⟩, step141050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141051⟩, step141052⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111631 : Forces 17 181 16 [1,3,0,0,9,15,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 9999 [(476,p 0x2185062c73143189325a0e290612828f34618830c2),(476,p 0x1f64c62c990838b1c318818c2),(953,p 0x759318b12840b1c318818c2)] ?_
  decide +kernel

theorem step111632 : Forces 17 181 16 [1,3,0,0,9,0,14,15,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 10002 [(400,p 0x10c28316398a18c48c620a92628f34618830c2),(267,p 0x85f358b18c50c62488e628d2c518828c2),(200,p 0x2164c62c78c628b1c318818c2),(733,p 0x1d64c62c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111633 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,10,15,0,6,5,2] [] Required := by
  refine priced 9999 [(430,p 0x2141ac20d5906a86b5264b41ca9262913c618830c2),(215,p 0x8506b073565ca41c890628f2c518828c2),(538,p 0x6b5a21080c63091c318818c2),(860,p 0x421018c61218c6)] ?_
  decide +kernel

theorem step111634 : Forces 17 181 16 [1,3,0,0,9,0,14,0,12,8,10,0,15,6,5,2] [] Required := by
  refine priced 3 [(1,p 0x3263164c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step89478 : Forces 17 181 15 [1,3,0,0,9,0,14,0,12,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step111628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111629⟩, step111630⟩, True.intro⟩, step111631⟩, True.intro⟩, step111632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111633⟩, step111634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89479 : Forces 17 181 15 [1,3,0,0,9,0,0,14,12,8,10,0,0,6,5,2] [] Required := by
  refine priced 10000 [(78,p 0x430a0c5906286b1231882ea92629134618830c2),(387,p 0x430a0c58e628631231882ea92629134618830c2),(233,p 0x859318b2278c628b24318818c2),(1162,p 0x759318b2268c628b1c318818c2),(466,p 0x739c2108)] ?_
  decide +kernel

theorem step89480 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,10,14,0,6,5,2] [] Required := by
  refine priced 10004 [(561,p 0x2141ac20d58e6a8caea92628f34618830c2),(187,p 0x10a0d60d6acbaa88e628f2c518828c2),(187,p 0xd6b489e68c628b1c318818c2),(280,p 0x35ad2278c63091c318818c2),(187,p 0x44f18c61218c6)] ?_
  decide +kernel

theorem step89481 : Forces 17 181 15 [1,3,0,0,9,0,0,0,12,8,10,0,14,6,5,2] [] Required := by
  refine collision 8 10 12 14 20 ?_
  decide +kernel

theorem step71563 : Forces 17 181 14 [1,3,0,0,9,0,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step89474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89475⟩, step89476⟩, True.intro⟩, step89477⟩, step89478⟩, step89479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89480⟩, step89481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53222 : Forces 17 181 13 [1,3,0,0,9,0,0,0,12,8,10,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71563
  decide +kernel

theorem step53223 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,10,12,0,6,5,2] [] Required := by
  refine priced 10000 [(163,p 0x8506b0835641aa3acb2b9462913c718838c2),(487,p 0x8506b0835639aa32cae990628f34618830c2),(244,p 0x35ad2a89e68c628b1c318818c2),(82,p 0x2a89e68c628b1c318818c2),(244,p 0x9a278c63091c318818c2)] ?_
  decide +kernel

theorem step53224 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,10,0,12,6,5,2] [] Required := by
  refine collision 9 11 12 14 18 ?_
  decide +kernel

theorem step53225 : Forces 17 181 13 [1,3,0,0,9,0,0,0,0,8,0,10,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10a0d621356a32caea92628f34618830c2),(4,p 0x10a0d621356a32baea90628f34618830c2),(12,p 0x10a0d61d356a32baa990628f34518828c2),(8,p 0x109ad619316a2eaa688e628b24418820c2),(4,p 0x1ad6992d6a2a8a278c62891c318818c2),(2,p 0x1ad68b5ac9a278c63091c318818c2)] ?_
  decide +kernel

theorem step53226 : Forces 17 181 13 [1,3,12,0,9,0,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64d13c63182108)] ?_
  decide +kernel

theorem step53227 : Forces 17 181 13 [1,3,0,12,9,0,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(164,p 0x8506b109cb5196574c8314418834618830c2),(164,p 0x8506b0e9ab5195d54c8314398834518828c2),(656,p 0x8506b0d98b5195d544831439882c518828c2),(164,p 0x192d6a2a89e318c1c318818c2),(163,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step89482 : Forces 17 181 15 [1,3,0,0,9,12,0,0,0,8,0,10,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x8506b109ab51965728e612728f34618830c2),(4,p 0x8506b109ab5195d728e610728f34618830c2),(12,p 0x8506b0e9ab5195d524e610728f34518828c2),(8,p 0x84d6b0c98b51755320e60e728b24418820c2),(4,p 0x6b5a64b5a8aa288e73091c318818c2),(2,p 0x6b5a2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step89483 : Forces 17 181 15 [1,3,14,0,9,12,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b59344739c2108)] ?_
  decide +kernel

theorem step89484 : Forces 17 181 15 [1,3,0,14,9,12,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 11 [(1,p 0x42835874d5a8caea92730839439c834518828c2),(1,p 0x16b59344739c18c6)] ?_
  decide +kernel

theorem step111635 : Forces 17 181 16 [1,3,0,0,9,12,14,0,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8cb25a0e290612828f34618830c2),(4,p 0x42835884d5a8cae5a0e290610828f34618830c2),(12,p 0x42835874d5a8cae520e250610828f34518828c2),(8,p 0x2135ac3262d45d5250710830b24418820c2),(4,p 0x1ad6992d6a2a89083891c318818c2),(2,p 0x1ad68b5ac99084091c318818c2)] ?_
  decide +kernel

theorem step111636 : Forces 17 181 16 [1,3,15,0,9,12,14,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad64c84202108)] ?_
  decide +kernel

theorem step111637 : Forces 17 181 16 [1,3,0,15,9,12,14,0,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 25 [(1,p 0x2141ac4272d46592d0714830941442083c718838c2),(1,p 0x10a0d61d356a32b948389418420a34518828c2)] ?_
  decide +kernel

theorem step141053 : Forces 17 181 17 [1,3,0,0,9,12,14,15,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141054 : Forces 17 181 17 [1,3,16,0,9,12,14,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step141055 : Forces 17 181 17 [1,3,0,16,9,12,14,15,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x8506b10a0b519312816938a498524a3c718838c2),(149,p 0x42835874c5a8c96940a49c4a4c34618830c2),(149,p 0x2141ac3662d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step164299 : Forces 17 181 18 [1,3,0,0,9,12,14,15,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164300 : Forces 17 181 18 [1,3,17,0,9,12,14,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164301 : Forces 17 181 18 [1,3,0,17,9,12,14,15,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164302 : Forces 17 181 18 [1,3,0,0,9,12,14,15,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164303 : Forces 17 181 18 [1,3,0,0,9,12,14,15,16,8,0,10,17,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x84d5a862d2316816b38f34618830c2),(4,p 0x84d5a862d22d6816b38f34618830c2),(12,p 0x3a6ad4316916b40f34518828c2),(8,p 0x19316a16b48b24418820c2),(4,p 0xc96b5091c318818c2),(2,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step141056 : Forces 17 181 17 [1,3,0,0,9,12,14,15,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164300⟩, step164301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164302⟩, True.intro⟩, step164303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141057 : Forces 17 181 17 [1,3,0,0,9,12,14,15,0,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step141058 : Forces 17 181 17 [1,3,0,0,9,12,14,15,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111638 : Forces 17 181 16 [1,3,0,0,9,12,14,15,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141054⟩, step141055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141056⟩, True.intro⟩, step141057⟩, True.intro⟩, step141058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141059 : Forces 17 181 17 [1,3,0,0,9,12,14,0,15,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141060 : Forces 17 181 17 [1,3,16,0,9,12,14,0,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step141061 : Forces 17 181 17 [1,3,0,16,9,12,14,0,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x10a0d621416a18b4992d0714830a41442083c718838c2),(149,p 0x8506b0e98b50c5a4b948389418420a34618830c2),(149,p 0x8506b0d98b50c5a4a948388418420a34518828c2)] ?_
  decide +kernel

theorem step164304 : Forces 17 181 18 [1,3,0,0,9,12,14,16,15,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164305 : Forces 17 181 18 [1,3,17,0,9,12,14,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164306 : Forces 17 181 18 [1,3,0,17,9,12,14,16,15,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 26 ?_
  decide +kernel

theorem step164307 : Forces 17 181 18 [1,3,0,0,9,12,14,16,15,8,17,10,0,6,5,2] [] Required := by
  refine collision 4 7 9 12 35 ?_
  decide +kernel

theorem step164308 : Forces 17 181 18 [1,3,0,0,9,12,14,16,15,8,0,10,17,6,5,2] [] Required := by
  refine collision 6 8 12 16 30 ?_
  decide +kernel

theorem step141062 : Forces 17 181 17 [1,3,0,0,9,12,14,16,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164305⟩, step164306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164307⟩, True.intro⟩, step164308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141063 : Forces 17 181 17 [1,3,0,0,9,12,14,0,15,8,16,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 26 ?_
  decide +kernel

theorem step141064 : Forces 17 181 17 [1,3,0,0,9,12,14,0,15,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 11 13 26 ?_
  decide +kernel

theorem step111639 : Forces 17 181 16 [1,3,0,0,9,12,14,0,15,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141060⟩, step141061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141062⟩, True.intro⟩, True.intro⟩, step141063⟩, True.intro⟩, step141064⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111640 : Forces 17 181 16 [1,3,0,0,9,12,14,0,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 10000 [(53,p 0x2141ac20d5906a8db25a0e29061482913c718838c2),(476,p 0x2141ac20d5906a8cb25a0e29061482913c718838c2),(53,p 0x2141ac20d5906a8cb25a0e290612828f34618830c2),(317,p 0xe6b4a9084091c318818c2),(477,p 0x4c842018c6)] ?_
  decide +kernel

theorem step111641 : Forces 17 181 16 [1,3,0,0,9,12,14,0,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 5 7 12 15 26 ?_
  decide +kernel

theorem step89485 : Forces 17 181 15 [1,3,0,0,9,12,14,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111636⟩, step111637⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111638⟩, step111639⟩, True.intro⟩, step111640⟩, True.intro⟩, step111641⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111642 : Forces 17 181 16 [1,3,0,0,9,12,0,14,0,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a8c98941728e612728f34618830c2),(4,p 0x42835884d5a8c96941728e610728f34618830c2),(12,p 0x42835874d5a8c96941524e610728f34518828c2),(8,p 0x426b5864c5a8b94941320e60e728b24418820c2),(4,p 0xd6b4c96b50a4a488e73091c318818c2),(2,p 0xd6b45ad625290e73891c318818c2)] ?_
  decide +kernel

theorem step111643 : Forces 17 181 16 [1,3,15,0,9,12,0,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6b5a2d6b12948739c2108)] ?_
  decide +kernel

theorem step111644 : Forces 17 181 16 [1,3,0,15,9,12,0,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 42 [(1,p 0x2141ac3a6ad464b4a0a92730839439c834618830c2),(2,p 0x2141ac3a6ad464b4a0a92730839439c834518828c2),(1,p 0x2141ac3662d464b4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step141065 : Forces 17 181 17 [1,3,0,0,9,12,15,14,0,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad464c4a05a4e292612928f34618830c2),(4,p 0x10a0d621356a325a502d2714930f34618830c2),(12,p 0x10a0d61d356a325a50292712930f34518828c2),(8,p 0x84d6b0c98b517292812938b24418820c2),(4,p 0x1ad6992d6a1494891c318818c2),(2,p 0x6b5a2d6b1294891c318818c2)] ?_
  decide +kernel

theorem step141066 : Forces 17 181 17 [1,3,16,0,9,12,15,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5894a42108)] ?_
  decide +kernel

theorem step141067 : Forces 17 181 17 [1,3,0,16,9,12,15,14,0,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x8506b10a0b519312816938a498524a3c718838c2),(149,p 0x42835874c5a8c96940a49c4a4c34618830c2),(149,p 0x2141ac3662d464a4a0524e34518828c2)] ?_
  decide +kernel

theorem step164309 : Forces 17 181 18 [1,3,0,0,9,12,15,14,16,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164310 : Forces 17 181 18 [1,3,17,0,9,12,15,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164311 : Forces 17 181 18 [1,3,0,17,9,12,15,14,16,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step164312 : Forces 17 181 18 [1,3,0,0,9,12,15,14,16,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164313 : Forces 17 181 18 [1,3,0,0,9,12,15,14,16,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141068 : Forces 17 181 17 [1,3,0,0,9,12,15,14,16,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164310⟩, step164311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164312⟩, True.intro⟩, step164313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141069 : Forces 17 181 17 [1,3,0,0,9,12,15,14,0,8,16,10,0,6,5,2] [] Required := by
  refine priced 10004 [(333,p 0x10a0d6106ac835464c4a05a4e292612929134618830c2),(334,p 0x10a0d6106ac735464c4a05a4e292612929134618830c2),(666,p 0x1294891c318818c2)] ?_
  decide +kernel

theorem step141070 : Forces 17 181 17 [1,3,0,0,9,12,15,14,0,8,0,10,16,6,5,2] [] Required := by
  refine collision 6 8 12 16 29 ?_
  decide +kernel

theorem step111645 : Forces 17 181 16 [1,3,0,0,9,12,15,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141066⟩, step141067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141068⟩, True.intro⟩, step141069⟩, True.intro⟩, step141070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111646 : Forces 17 181 16 [1,3,0,0,9,12,0,14,15,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac4272d4316918b41528e612728f34618830c2),(185,p 0x2141ac3a6ad4316916b41524e610728f34618830c2),(185,p 0x6b5a2d6b0e73891c318818c2),(185,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111647 : Forces 17 181 16 [1,3,0,0,9,12,0,14,0,8,15,10,0,6,5,2] [] Required := by
  refine priced 16 [(1,p 0x2141ac20d58f6a8c98941728e612729134618830c2),(1,p 0x6b5a25290e73891c318818c2),(1,p 0x4a521ce71218c6)] ?_
  decide +kernel

theorem step111648 : Forces 17 181 16 [1,3,0,0,9,12,0,14,0,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89486 : Forces 17 181 15 [1,3,0,0,9,12,0,14,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111643⟩, step111644⟩, True.intro⟩, True.intro⟩, step111645⟩, True.intro⟩, step111646⟩, True.intro⟩, step111647⟩, True.intro⟩, step111648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111649 : Forces 17 181 16 [1,3,0,0,9,12,0,0,14,8,0,10,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d265728e612728f34618830c2),(4,p 0x42835884d5a862d25d728e610728f34618830c2),(12,p 0x42835874d5a862d25d524e610728f34518828c2),(8,p 0x426b5864c5a85ad255320e60e728b24418820c2),(4,p 0x1ad6992d6a2288e73091c318818c2),(2,p 0x1ad68b5ac88e73891c318818c2)] ?_
  decide +kernel

theorem step111650 : Forces 17 181 16 [1,3,15,0,9,12,0,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd6b45ad644739c2108)] ?_
  decide +kernel

theorem step111651 : Forces 17 181 16 [1,3,0,15,9,12,0,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 9999 [(556,p 0x2141ac426ad4316932a94730939439c834618830c2),(277,p 0x2141ac3a62d431692ea92730839439c834618830c2),(278,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step141071 : Forces 17 181 17 [1,3,0,0,9,12,15,0,14,8,0,10,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2141ac426ad43169325a0e290612828f34618830c2),(4,p 0x2141ac426ad431692e5a0e290610828f34618830c2),(12,p 0x2141ac3a6ad431692e520e250610828f34518828c2),(8,p 0x109ad619316a16b495250710830b24418820c2),(4,p 0x6b5a64b5a889083891c318818c2),(2,p 0x6b5a2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step141072 : Forces 17 181 17 [1,3,16,0,9,12,15,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x35ad16b5884202108)] ?_
  decide +kernel

theorem step141073 : Forces 17 181 17 [1,3,0,16,9,12,15,0,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10000 [(448,p 0x10a0d621416a18b4992d0714830a41442083c718838c2),(149,p 0x8506b0e98b50c5a4b948389418420a34618830c2),(149,p 0x8506b0d98b50c5a4a948388418420a34518828c2)] ?_
  decide +kernel

theorem step164314 : Forces 17 181 18 [1,3,0,0,9,12,15,16,14,8,0,10,0,6,5,2] [17] Required := by
  refine priced 282 [(4,p 0x42835884d5a862d2316816b38f34618830c2),(4,p 0x42835884d5a862d22d6816b38f34618830c2),(12,p 0x2141ac3a6ad4316916b40f34518828c2),(8,p 0x109ad619316a16b48b24418820c2),(4,p 0xd6b4c96b5091c318818c2),(2,p 0x35ad16b5891c318818c2)] ?_
  decide +kernel

theorem step164315 : Forces 17 181 18 [1,3,17,0,9,12,15,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step164316 : Forces 17 181 18 [1,3,0,17,9,12,15,16,14,8,0,10,0,6,5,2] [] Required := by
  refine collision 3 6 7 10 38 ?_
  decide +kernel

theorem step164317 : Forces 17 181 18 [1,3,0,0,9,12,15,16,14,8,17,10,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 27 ?_
  decide +kernel

theorem step164318 : Forces 17 181 18 [1,3,0,0,9,12,15,16,14,8,0,10,17,6,5,2] [] Required := by
  refine collision 7 9 12 16 30 ?_
  decide +kernel

theorem step141074 : Forces 17 181 17 [1,3,0,0,9,12,15,16,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step164314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164315⟩, step164316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164317⟩, True.intro⟩, step164318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141075 : Forces 17 181 17 [1,3,0,0,9,12,15,0,14,8,16,10,0,6,5,2] [] Required := by
  refine priced 9997 [(714,p 0x8506b0835639aa32520e290612828f34618830c2),(357,p 0x1084091c318818c2),(358,p 0x21081218c6)] ?_
  decide +kernel

theorem step141076 : Forces 17 181 17 [1,3,0,0,9,12,15,0,14,8,0,10,16,6,5,2] [] Required := by
  refine collision 5 7 12 15 27 ?_
  decide +kernel

theorem step111652 : Forces 17 181 16 [1,3,0,0,9,12,15,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step141071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141072⟩, step141073⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141074⟩, True.intro⟩, True.intro⟩, step141075⟩, True.intro⟩, step141076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111653 : Forces 17 181 16 [1,3,0,0,9,12,0,15,14,8,0,10,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2141ac4272d4316918b41528e612728f34618830c2),(185,p 0x2141ac3a6ad4316916b41524e610728f34618830c2),(185,p 0x6b5a2d6b0e73891c318818c2),(185,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step111654 : Forces 17 181 16 [1,3,0,0,9,12,0,0,14,8,15,10,0,6,5,2] [] Required := by
  refine priced 9997 [(168,p 0x2141ac20d5906a86b5265728e61472913c718838c2),(168,p 0x10a0d6106ac735465728e612728f34618830c2),(168,p 0x10a0d6106ac6b5465728e612728f34618830c2),(168,p 0x10a0d6106ac6b545d528e612728f34618830c2),(420,p 0xd6b488e73891c318818c2),(169,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step111655 : Forces 17 181 16 [1,3,0,0,9,12,0,0,14,8,0,10,15,6,5,2] [] Required := by
  refine collision 4 6 12 14 21 ?_
  decide +kernel

theorem step89487 : Forces 17 181 15 [1,3,0,0,9,12,0,0,14,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step111649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111650⟩, step111651⟩, True.intro⟩, True.intro⟩, step111652⟩, step111653⟩, True.intro⟩, True.intro⟩, step111654⟩, True.intro⟩, step111655⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89488 : Forces 17 181 15 [1,3,0,0,9,12,0,0,0,8,14,10,0,6,5,2] [] Required := by
  refine priced 10000 [(299,p 0x42835841ab20d51b65728e61472913c718838c2),(223,p 0x42835841ab20d51b65528e612728f34618830c2),(25,p 0x42835839ab1ad5195d524e610728f34618830c2),(846,p 0xd6b4aa278e730b1c318818c2),(149,p 0x264210)] ?_
  decide +kernel

theorem step89489 : Forces 17 181 15 [1,3,0,0,9,12,0,0,0,8,0,10,14,6,5,2] [] Required := by
  refine priced 282 [(4,p 0x109ab51965728e612728f34618830c2),(4,p 0x109ab5195d728e610728f34618830c2),(12,p 0xe9ab5195d524e610728f34518828c2),(8,p 0xc98b51755320e60e728b24418820c2),(4,p 0x64b5a8aa288e73091c318818c2),(2,p 0x2d6b2688e73891c318818c2)] ?_
  decide +kernel

theorem step71564 : Forces 17 181 14 [1,3,0,0,9,12,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine splitGap ?_ step89482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89483⟩, step89484⟩, True.intro⟩, True.intro⟩, step89485⟩, step89486⟩, step89487⟩, True.intro⟩, step89488⟩, True.intro⟩, step89489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53228 : Forces 17 181 13 [1,3,0,0,9,12,0,0,0,8,0,10,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71564
  decide +kernel

end Pure17L181

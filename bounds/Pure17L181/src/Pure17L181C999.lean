import Pure17L181C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure17L181
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step52937 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,0,9,0,0,6,5,2] [12] Required := by
  refine priced 282 [(4,p 0x10c283166d931282e51cc4cf34618830c2),(4,p 0x10c283166d92d282e51cc44f34618830c2),(12,p 0x10c273166d92d282a49cc44f34518828c2),(8,p 0x10b6631665729282641cc3cb24418820c2),(4,p 0x36c98c59729292239cc3491c318818c2),(2,p 0x3663185494a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step52938 : Forces 17 181 13 [1,3,12,0,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c2a4a521ce7162108)] ?_
  decide +kernel

theorem step88810 : Forces 17 181 15 [1,3,0,12,0,10,0,8,0,0,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b36c98941728e626394834618830c2),(4,p 0x861418b36c96941728e622394834618830c2),(12,p 0x861398b36c96941524e622394834518828c2),(8,p 0x85b318b32b94941320e61e294824418820c2),(4,p 0x6d9318b2e5252447398314a1c318818c2),(2,p 0x6cc630a92948739c294a1c318818c2)] ?_
  decide +kernel

theorem step88811 : Forces 17 181 15 [1,3,14,12,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc630a92948739c294a)] ?_
  decide +kernel

theorem step88812 : Forces 17 181 15 [1,3,0,12,14,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(370,p 0x430a0c59b64c4a0b94730939441c834618830c2),(186,p 0x430a0c59b64b4a0a92730839441c834618830c2),(185,p 0x4309cc59964b4a0a92730839441c834618830c2),(185,p 0x10b663165d729282241cc24418820c2),(185,p 0x2a4a52)] ?_
  decide +kernel

theorem step110354 : Forces 17 181 16 [1,3,0,12,0,10,14,8,0,0,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c59b64c4a05a4e292626394834618830c2),(4,p 0x430a0c59b64b4a05a4e292622394834618830c2),(12,p 0x4309cc59b64b4a0524e252622394834518828c2),(8,p 0x216cc62ccae525025271e294824418820c2),(4,p 0xdb263165ca4a4314a1c318818c2),(2,p 0x3663185494a4294a1c318818c2)] ?_
  decide +kernel

theorem step110355 : Forces 17 181 16 [1,3,15,12,0,10,14,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663185494a4294a)] ?_
  decide +kernel

theorem step110356 : Forces 17 181 16 [1,3,0,12,15,10,14,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(222,p 0x10c283166d9312816938a4984a4a34618830c2),(445,p 0x861418b36c96940b49c524c34618830c2),(222,p 0x42d98c5995ca4a04a4e24418820c2),(222,p 0x1b318c2a4a521c318818c2)] ?_
  decide +kernel

theorem step110357 : Forces 17 181 16 [1,3,0,12,0,10,14,8,15,0,9,0,0,6,5,2] [] Required := by
  refine priced 10005 [(455,p 0x2185062cd98a48c5205a8e294626414834618830c2),(303,p 0x85d318b325a9229481e314824418820c2),(303,p 0x85b318b325a9229481a314824418820c2),(151,p 0x42d98c59729491a294824418820c2)] ?_
  decide +kernel

theorem step110358 : Forces 17 181 16 [1,3,0,12,0,10,14,8,0,15,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step110359 : Forces 17 181 16 [1,3,0,12,0,10,14,8,0,0,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step110360 : Forces 17 181 16 [1,3,0,12,0,10,14,8,0,0,9,0,15,6,5,2] [] Required := by
  refine priced 10000 [(357,p 0x10a0c59f64c4a05a4e292626414834618830c2),(1429,p 0x3663165d525281a294824318818c2),(357,p 0x5494a4294a),(357,p 0x4a52)] ?_
  decide +kernel

theorem step88813 : Forces 17 181 15 [1,3,0,12,0,10,14,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110355⟩, True.intro⟩, step110356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110357⟩, step110358⟩, True.intro⟩, step110359⟩, step110360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88814 : Forces 17 181 15 [1,3,0,12,0,10,0,8,14,0,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(435,p 0x430a0c59b314918a41728e626414834618830c2),(72,p 0x430a0c599314916a41524e622394834618830c2),(218,p 0x42e98c5992d4914a41320e61a314824418820c2),(362,p 0x42d98c5992d4914a41320e61a314824418820c2),(72,p 0x216cc62cb94a49120e61a294824418820c2)] ?_
  decide +kernel

theorem step88815 : Forces 17 181 15 [1,3,0,12,0,10,0,8,0,14,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(111,p 0x430a0c58e628c98941728e626414834618830c2),(333,p 0x430a0c58e628c98941728e622414834618830c2),(112,p 0x430a0c58d628c98941728e622414834618830c2),(111,p 0x42d98c58c628b94941320e61e314824418820c2),(222,p 0x42d98c58c628b94941320e61a314824418820c2),(222,p 0x1f64c62ca92941120e61a294824418820c2)] ?_
  decide +kernel

theorem step88816 : Forces 17 181 15 [1,3,0,12,0,10,0,8,0,0,9,14,0,6,5,2] [] Required := by
  refine priced 10001 [(625,p 0x42835841ab36c98941728e622414834618830c2),(170,p 0x2139ac32b94941320e61a314824418820c2),(171,p 0x2135ac2ea92941120e61a294824418820c2),(57,p 0xa92948739c294a1c318818c2),(284,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step88817 : Forces 17 181 15 [1,3,0,12,0,10,0,8,0,0,9,0,14,6,5,2] [] Required := by
  refine priced 10000 [(526,p 0x21418b36c96941524e62239482c518828c2),(527,p 0x1b318b2eb94941120e61a314824418820c2),(526,p 0x1b318b2ea92941120e61a294824318818c2),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step71480 : Forces 17 181 14 [1,3,0,12,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88811⟩, True.intro⟩, step88812⟩, True.intro⟩, step88813⟩, True.intro⟩, step88814⟩, step88815⟩, True.intro⟩, step88816⟩, step88817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52939 : Forces 17 181 13 [1,3,0,12,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71480
  decide +kernel

theorem step52940 : Forces 17 181 13 [1,3,0,0,12,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 9995 [(271,p 0x861418b3ac98941728e612729134618830c2),(317,p 0x861418b36c98941728e612729134618830c2),(45,p 0x861418b32c96941524e610728f34618830c2),(227,p 0x42c98c5975494a088e730b24318818c2),(135,p 0x3a63185d325281073891c318818c2),(362,p 0xd98c61725290e73891c318818c2)] ?_
  decide +kernel

theorem step52941 : Forces 17 181 13 [1,3,0,0,0,10,12,8,0,0,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(417,p 0x861418b3ac98940b49c524c4d134618830c2),(416,p 0x42e98c5995ca4a04a4e3cd24418820c2),(834,p 0x1d64c62cba64a503491c318818c2),(833,p 0x2108)] ?_
  decide +kernel

theorem step52942 : Forces 17 181 13 [1,3,0,0,0,10,0,8,12,0,9,0,0,6,5,2] [] Required := by
  refine priced 10000 [(635,p 0x861418b36629231482e51cc4cf34618830c2),(317,p 0x85b318b2e5a9229482641cc34b24418820c2),(159,p 0xd98c60a52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step88818 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,12,9,0,0,6,5,2] [14] Required := by
  refine priced 282 [(4,p 0x861418b1ac51931282e51cc4cf34618830c2),(4,p 0x861418b1ac5192d282e51cc44f34618830c2),(12,p 0x861398b1ac5192d282a49cc44f34518828c2),(8,p 0x85b318b18c51729282641cc3cb24418820c2),(4,p 0xdb2631629292239cc3491c318818c2),(2,p 0xd98c6094a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88819 : Forces 17 181 15 [1,3,14,0,0,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x6cc6304a521ce7162108)] ?_
  decide +kernel

theorem step110361 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e626394834618830c2),(4,p 0x430a0c58d628c96941728e622394834618830c2),(12,p 0x4309cc58d628c96941524e622394834518828c2),(8,p 0x42d98c58c628b94941320e61e294824418820c2),(4,p 0x1b64c62c5252447398314a1c318818c2),(2,p 0x1b318c12948739c294a1c318818c2)] ?_
  decide +kernel

theorem step110362 : Forces 17 181 16 [1,3,15,14,0,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c294a)] ?_
  decide +kernel

theorem step110363 : Forces 17 181 16 [1,3,0,14,15,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step139367 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step139368 : Forces 17 181 17 [1,3,16,14,0,10,15,8,0,12,9,0,0,6,5,2] [] Required := by
  refine collision 1 4 5 8 33 ?_
  decide +kernel

theorem step139369 : Forces 17 181 17 [1,3,0,14,16,10,15,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10005 [(541,p 0x861418b1cc519312816938a4984a4a34618830c2),(270,p 0x216cc62c63145ca4a04a4e24418820c2),(270,p 0x859318b2a4a5024418820c2),(270,p 0xc63018c6)] ?_
  decide +kernel

theorem step139370 : Forces 17 181 17 [1,3,0,14,0,10,15,8,16,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(417,p 0x430a0c58e6286312318826414834618830c2),(833,p 0x10b66316318a1a314824418820c2),(417,p 0xc630294a)] ?_
  decide +kernel

theorem step139371 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,12,9,16,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 25 ?_
  decide +kernel

theorem step139372 : Forces 17 181 17 [1,3,0,14,0,10,15,8,0,12,9,0,16,6,5,2] [] Required := by
  refine priced 10003 [(385,p 0x85062c831464c4a05a4e292626414834618830c2),(384,p 0x3a6316318a2e525025271e314824418820c2),(769,p 0xc98c59525281a294824318818c2)] ?_
  decide +kernel

theorem step110364 : Forces 17 181 16 [1,3,0,14,0,10,15,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139368⟩, True.intro⟩, step139369⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139370⟩, True.intro⟩, True.intro⟩, step139371⟩, step139372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110365 : Forces 17 181 16 [1,3,0,14,0,10,0,8,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(303,p 0x2185062c7314318918c4172ce626414834618830c2),(152,p 0x2185062c6b14318918c41728e626414834618830c2),(151,p 0x85b318b18c51320e61e314824418820c2),(606,p 0x85b318b18c51120e61a314824418820c2)] ?_
  decide +kernel

theorem step110366 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,12,9,15,0,6,5,2] [] Required := by
  refine priced 10000 [(606,p 0x2141ac20d58e6a8c98941728e622414834618830c2),(303,p 0x84d6b0b94941120e61a294824418820c2),(152,p 0x12948739c294a1c318818c2),(454,p 0x25290e738529418c6)] ?_
  decide +kernel

theorem step110367 : Forces 17 181 16 [1,3,0,14,0,10,0,8,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88820 : Forces 17 181 15 [1,3,0,14,0,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110362⟩, True.intro⟩, step110363⟩, True.intro⟩, step110364⟩, True.intro⟩, step110365⟩, True.intro⟩, True.intro⟩, step110366⟩, step110367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110368 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98941728e612728f34618830c2),(4,p 0x430a0c58d628c96941728e610728f34618830c2),(12,p 0x4309cc58d628c96941524e610728f34518828c2),(8,p 0x42d98c58c628b94941320e60e728b24418820c2),(4,p 0x36c98c58a4a488e73091c318818c2),(2,p 0x36631825290e73891c318818c2)] ?_
  decide +kernel

theorem step110369 : Forces 17 181 16 [1,3,15,0,14,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x1b318c12948739c2108)] ?_
  decide +kernel

theorem step110370 : Forces 17 181 16 [1,3,0,15,14,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10003 [(513,p 0x2185062c731464c4a0b94730939441c834618830c2),(513,p 0x10b66316318a2e525044839839ca24418820c2),(256,p 0xd98c6094a439ce1c318818c2)] ?_
  decide +kernel

theorem step110371 : Forces 17 181 16 [1,3,0,0,14,10,15,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c731464c4a05a4e292612929134618830c2),(277,p 0x85b318b18c517292812938d24418820c2),(278,p 0x1d318c1294891c318818c2),(278,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step110372 : Forces 17 181 16 [1,3,0,0,14,10,0,8,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c7314318918c41728e612729134618830c2),(277,p 0x85b318b18c51320e60e728d24418820c2),(278,p 0x1d318c0e73891c318818c2),(278,p 0x1b318c0e73891c318818c2)] ?_
  decide +kernel

theorem step110373 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 4 6 10 12 24 ?_
  decide +kernel

theorem step110374 : Forces 17 181 16 [1,3,0,0,14,10,0,8,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88821 : Forces 17 181 15 [1,3,0,0,14,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110369⟩, step110370⟩, True.intro⟩, True.intro⟩, step110371⟩, True.intro⟩, step110372⟩, True.intro⟩, True.intro⟩, step110373⟩, step110374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110375 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,12,9,0,0,6,5,2] [15] Required := by
  refine priced 282 [(4,p 0x430a0c58d628c98940b49c524c4cf34618830c2),(4,p 0x430a0c58d628c96940b49c524c44f34618830c2),(12,p 0x4309cc58d628c96940a49c4a4c44f34518828c2),(8,p 0x216cc62c63145ca4a04a4e3cb24418820c2),(4,p 0x1b64c62c52523491c318818c2),(2,p 0x6cc6304a522c91c318818c2)] ?_
  decide +kernel

theorem step110376 : Forces 17 181 16 [1,3,15,0,0,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x3663182529162108)] ?_
  decide +kernel

theorem step139373 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,12,9,0,0,6,5,2] [16] Required := by
  refine priced 282 [(4,p 0x2185062c6b1464c4a05a4e292626394834618830c2),(4,p 0x2185062c6b1464b4a05a4e292622394834618830c2),(12,p 0x2184e62c6b1464b4a0524e252622394834518828c2),(8,p 0x10b66316318a2e525025271e294824418820c2),(4,p 0x36c98c58a4a4314a1c318818c2),(2,p 0xd98c6094a4294a1c318818c2)] ?_
  decide +kernel

theorem step139374 : Forces 17 181 17 [1,3,16,15,0,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0xd98c6094a4294a)] ?_
  decide +kernel

theorem step139375 : Forces 17 181 17 [1,3,0,15,16,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 9996 [(571,p 0x861418b1cc519312816938a4984a4a34618830c2),(191,p 0x216cc62c63145ca4a04a4e24418820c2),(190,p 0x859318b2a4a5024418820c2),(286,p 0x6cc6304a521c318818c2)] ?_
  decide +kernel

theorem step139376 : Forces 17 181 17 [1,3,0,15,0,10,14,8,16,12,9,0,0,6,5,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step139377 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,12,9,16,0,6,5,2] [] Required := by
  refine priced 33 [(1,p 0x10a0d6106ac835464c4a05a4e2d2626414834618830c2),(1,p 0x10a0d6106ac735464c4a05a4e2d2626414834618830c2),(3,p 0x1ad6894a4294a1c318818c2)] ?_
  decide +kernel

theorem step139378 : Forces 17 181 17 [1,3,0,15,0,10,14,8,0,12,9,0,16,6,5,2] [] Required := by
  refine collision 6 8 12 14 22 ?_
  decide +kernel

theorem step110377 : Forces 17 181 16 [1,3,0,15,0,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step139373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139374⟩, True.intro⟩, step139375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139376⟩, True.intro⟩, True.intro⟩, step139377⟩, step139378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110378 : Forces 17 181 16 [1,3,0,0,15,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x2185062c731464c4a05a4e292612929134618830c2),(277,p 0x85b318b18c517292812938d24418820c2),(278,p 0x1d318c1294891c318818c2),(278,p 0x1b318c1294891c318818c2)] ?_
  decide +kernel

theorem step110379 : Forces 17 181 16 [1,3,0,0,0,10,14,8,15,12,9,0,0,6,5,2] [] Required := by
  refine priced 10004 [(556,p 0x861418b1ac50c62463104cf34618830c2),(555,p 0x216cc62c63143cb24418820c2)] ?_
  decide +kernel

theorem step110380 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,12,9,15,0,6,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step110381 : Forces 17 181 16 [1,3,0,0,0,10,14,8,0,12,9,0,15,6,5,2] [] Required := by
  refine collision 9 11 12 14 21 ?_
  decide +kernel

theorem step88822 : Forces 17 181 15 [1,3,0,0,0,10,14,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step110375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110376⟩, step110377⟩, step110378⟩, True.intro⟩, True.intro⟩, True.intro⟩, step110379⟩, True.intro⟩, True.intro⟩, step110380⟩, step110381⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88823 : Forces 17 181 15 [1,3,0,0,0,10,0,8,14,12,9,0,0,6,5,2] [] Required := by
  refine priced 9999 [(106,p 0x430a0c5906286b1231882e51cc4d134618830c2),(370,p 0x430a0c58e628631231882e51cc4d134618830c2),(212,p 0x10b66316318a2641cc3cd24418820c2),(106,p 0x10b66316318a2641cc34d24418820c2),(211,p 0x10b66316318a2641cc34b24418820c2),(53,p 0x6d9318b2239cc3491c318818c2),(318,p 0x6cc63039ce3491c318818c2)] ?_
  decide +kernel

theorem step88824 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,12,9,14,0,6,5,2] [] Required := by
  refine priced 10002 [(629,p 0x42835841ab1cd51931282e51cc45134618830c2),(126,p 0x109ad61729282641cc34b24418820c2),(251,p 0x1cd69525282239cc3491c318818c2),(63,p 0x6b5a25292239cc2c91c318818c2),(252,p 0x94a439ce2c91c318818c2)] ?_
  decide +kernel

theorem step88825 : Forces 17 181 15 [1,3,0,0,0,10,0,8,0,12,9,0,14,6,5,2] [] Required := by
  refine priced 10004 [(667,p 0x21418b1cc5192d282e51cc44f34618830c2),(666,p 0x18c61525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step71481 : Forces 17 181 14 [1,3,0,0,0,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step88818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step88819⟩, step88820⟩, step88821⟩, True.intro⟩, step88822⟩, True.intro⟩, step88823⟩, True.intro⟩, True.intro⟩, step88824⟩, step88825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52943 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,12,9,0,0,6,5,2] [] Required := by
  refine advance 13 16 ?_ step71481
  decide +kernel

theorem step52944 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,0,9,12,0,6,5,2] [] Required := by
  refine priced 10001 [(118,p 0x8506b0835675931282e51cc4d134618830c2),(117,p 0x8506b0835675931282e51cc45134618830c2),(118,p 0x8506b0835675931282e51cc44f34618830c2),(353,p 0x8506b083566d931282a51cc44f34618830c2),(235,p 0x6b5a5d325282239cc2c91c318818c2),(235,p 0x6b5a55325282239cc2c91c318818c2),(118,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step52945 : Forces 17 181 13 [1,3,0,0,0,10,0,8,0,0,9,0,12,6,5,2] [] Required := by
  refine priced 10000 [(401,p 0x4283167592d282e51cc4d134618830c2),(28,p 0x4283167592d282a49cc44f34618830c2),(85,p 0x4283166d92d282a49cc44f34618830c2),(28,p 0x4283166d92d282a49cc3cd24418820c2),(317,p 0x3a63165d729282241cc34d24418820c2),(11,p 0x3a63165d525282239cc34b1c318818c2),(249,p 0x3663165d525282239cc34b1c318818c2),(67,p 0x3663165d525282239cc2c91c318818c2),(260,p 0x63185d525282239cc2c91c318818c2)] ?_
  decide +kernel

theorem step28761 : Forces 17 181 12 [1,3,0,0,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step52937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52938⟩, step52939⟩, step52940⟩, True.intro⟩, step52941⟩, True.intro⟩, step52942⟩, step52943⟩, True.intro⟩, step52944⟩, step52945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11837 : Forces 17 181 11 [1,3,0,0,0,10,0,8,0,0,9,0,0,6,5,2] [] Required := by
  refine advance 13 15 ?_ step28761
  decide +kernel

end Pure17L181

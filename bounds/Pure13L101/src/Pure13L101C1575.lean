import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19122 : Forces 13 101 8 [1,0,0,4,0,0,0,0,0,6,3,2] [7] Required := by
  refine priced 18 [(1,p 0x6594d34472905962882),(1,p 0x6534d13c62904922082),(1,p 0x4d344f34529038e1882)] ?_
  decide +kernel

theorem step19123 : Forces 13 101 8 [1,7,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 10001 [(345,p 0x329a279a31482c418820c2),(689,p 0x268a2696294824418820c2),(3449,p 0x4d13cd2c529018c6),(4138,p 0x2689e318c)] ?_
  decide +kernel

theorem step19124 : Forces 13 101 8 [1,0,7,4,0,0,0,0,0,6,3,2] [] Required := by
  refine collision 2 4 9 12 11 ?_
  decide +kernel

theorem step19125 : Forces 13 101 8 [1,0,0,4,7,0,0,0,0,6,3,2] [] Required := by
  refine collision 3 5 9 12 11 ?_
  decide +kernel

theorem step42274 : Forces 13 101 9 [1,0,0,4,0,7,0,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step42275 : Forces 13 101 9 [1,8,0,4,0,7,0,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42276 : Forces 13 101 9 [1,0,8,4,0,7,0,0,0,6,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61a314818a3122082),(1666,p 0x2239ce)] ?_
  decide +kernel

theorem step42277 : Forces 13 101 9 [1,0,0,4,8,7,0,0,0,6,3,2] [] Required := by
  refine priced 16 [(2,p 0xca688e730739448a1082),(1,p 0x4d144739848a1082),(5,p 0x1344739c48a1082)] ?_
  decide +kernel

theorem step149331 : Forces 13 101 11 [1,0,0,4,0,7,8,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step149332 : Forces 13 101 11 [1,10,0,4,0,7,8,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step149333 : Forces 13 101 11 [1,0,10,4,0,7,8,0,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0xcb24a0e21061e394818a3122082),(1,p 0xca6420e21061e314814a3122082),(2,p 0x26421014a50a1082),(2,p 0x4210)] ?_
  decide +kernel

theorem step149334 : Forces 13 101 11 [1,0,0,4,10,7,8,0,0,6,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2620e29061082884107962882),(1765,p 0x1544841c48a1082),(1176,p 0x54842048a1082),(883,p 0x842038a1082)] ?_
  decide +kernel

theorem step321103 : Forces 13 101 13 [1,0,0,4,0,7,8,10,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step425292 : Forces 13 101 15 [1,12,0,4,0,7,8,10,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425293 : Forces 13 101 15 [1,12,14,4,0,7,8,10,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425294 : Forces 13 101 15 [1,12,0,4,14,7,8,10,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425295 : Forces 13 101 15 [1,12,0,4,0,7,8,10,14,6,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step388877 : Forces 13 101 14 [1,12,0,4,0,7,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step425292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425293⟩, True.intro⟩, step425294⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321104 : Forces 13 101 13 [1,12,0,4,0,7,8,10,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step388877
  decide +kernel

theorem step321105 : Forces 13 101 13 [1,0,12,4,0,7,8,10,0,6,3,2] [] Required := by
  refine priced 10006 [(455,p 0x64c4a0624e2d262241481ca3162882),(454,p 0x12948d14a40a1082),(2727,p 0x4a5214a50a1082)] ?_
  decide +kernel

theorem step321106 : Forces 13 101 13 [1,0,0,4,12,7,8,10,0,6,3,2] [] Required := by
  refine priced 2 [(1,p 0xa4a448a1082)] ?_
  decide +kernel

theorem step321107 : Forces 13 101 13 [1,0,0,4,0,7,8,10,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step227722 : Forces 13 101 12 [1,0,0,4,0,7,8,10,0,6,3,2] [] Required := by
  refine splitGap ?_ step321103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321104⟩, step321105⟩, True.intro⟩, step321106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149335 : Forces 13 101 11 [1,0,0,4,0,7,8,10,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step227722
  decide +kernel

theorem step149336 : Forces 13 101 11 [1,0,0,4,0,7,8,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x64941c420c3c72905922082),(1,p 0x42102c529048a1082),(1,p 0x10840529438a1082)] ?_
  decide +kernel

theorem step87476 : Forces 13 101 10 [1,0,0,4,0,7,8,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step149331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149332⟩, step149333⟩, True.intro⟩, step149334⟩, True.intro⟩, True.intro⟩, step149335⟩, step149336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42278 : Forces 13 101 9 [1,0,0,4,0,7,8,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step87476
  decide +kernel

theorem step149337 : Forces 13 101 11 [1,0,0,4,0,7,0,8,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step149338 : Forces 13 101 11 [1,10,0,4,0,7,0,8,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step149339 : Forces 13 101 11 [1,0,10,4,0,7,0,8,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e61e394818a3122082),(417,p 0xc94941120e61a314814a3122082),(1250,p 0x39ce14a50a1082),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step149340 : Forces 13 101 11 [1,0,0,4,10,7,0,8,0,6,3,2] [] Required := by
  refine priced 10003 [(122,p 0xc98941928e61072883906962882),(610,p 0xc98941320e61072883906962882),(122,p 0xc98941320e61072883906922082),(1707,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step321108 : Forces 13 101 13 [1,0,0,4,0,7,10,8,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step425296 : Forces 13 101 15 [1,12,0,4,0,7,10,8,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425297 : Forces 13 101 15 [1,12,14,4,0,7,10,8,0,6,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425298 : Forces 13 101 15 [1,12,0,4,14,7,10,8,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425299 : Forces 13 101 15 [1,12,0,4,0,7,10,8,14,6,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step388878 : Forces 13 101 14 [1,12,0,4,0,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step425296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425297⟩, True.intro⟩, step425298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321109 : Forces 13 101 13 [1,12,0,4,0,7,10,8,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step388878
  decide +kernel

theorem step388879 : Forces 13 101 14 [1,0,12,4,0,7,10,8,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388880 : Forces 13 101 14 [1,13,12,4,0,7,10,8,0,6,3,2] [] Required := by
  refine collision 1 3 5 8 25 ?_
  decide +kernel

theorem step388881 : Forces 13 101 14 [1,0,12,4,13,7,10,8,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step388882 : Forces 13 101 14 [1,0,12,4,0,7,10,8,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step321110 : Forces 13 101 13 [1,0,12,4,0,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step388879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388880⟩, True.intro⟩, True.intro⟩, step388881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321111 : Forces 13 101 13 [1,0,0,4,12,7,10,8,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98940949c6922082),(1,p 0x94a448a1082)] ?_
  decide +kernel

theorem step321112 : Forces 13 101 13 [1,0,0,4,0,7,10,8,12,6,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step227723 : Forces 13 101 12 [1,0,0,4,0,7,10,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step321108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321109⟩, step321110⟩, True.intro⟩, step321111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149341 : Forces 13 101 11 [1,0,0,4,0,7,10,8,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step227723
  decide +kernel

theorem step149342 : Forces 13 101 11 [1,0,0,4,0,7,0,8,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step87477 : Forces 13 101 10 [1,0,0,4,0,7,0,8,0,6,3,2] [] Required := by
  refine splitGap ?_ step149337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149338⟩, step149339⟩, True.intro⟩, step149340⟩, True.intro⟩, step149341⟩, True.intro⟩, step149342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42279 : Forces 13 101 9 [1,0,0,4,0,7,0,8,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step87477
  decide +kernel

theorem step42280 : Forces 13 101 9 [1,0,0,4,0,7,0,0,8,6,3,2] [] Required := by
  refine priced 10002 [(63,p 0xca641cc3c72906922082),(755,p 0xca641cc3c72905922082),(63,p 0x9a641cc3c62905922082),(566,p 0x9a641cc3c62904922082),(62,p 0x99e39cc3462904922082),(189,p 0x2278e730d18a40a1082)] ?_
  decide +kernel

theorem step19126 : Forces 13 101 8 [1,0,0,4,0,7,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42275⟩, step42276⟩, True.intro⟩, step42277⟩, True.intro⟩, step42278⟩, step42279⟩, step42280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42281 : Forces 13 101 9 [1,0,0,4,0,0,7,0,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step42282 : Forces 13 101 9 [1,8,0,4,0,0,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42283 : Forces 13 101 9 [1,0,8,4,0,0,7,0,0,6,3,2] [] Required := by
  refine priced 8 [(1,p 0x1954941c89e314814a3122082),(1,p 0x9a2420e3cb14a40a1082)] ?_
  decide +kernel

theorem step42284 : Forces 13 101 9 [1,0,0,4,8,0,7,0,0,6,3,2] [] Required := by
  refine priced 9998 [(571,p 0x1964b41c89062883106962882),(286,p 0x194c841c88e62873105922082),(143,p 0x194c841c78e628631058e1882),(1571,p 0x990840631838a1082)] ?_
  decide +kernel

theorem step149343 : Forces 13 101 11 [1,0,0,4,0,8,7,0,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step149344 : Forces 13 101 11 [1,10,0,4,0,8,7,0,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step149345 : Forces 13 101 11 [1,0,10,4,0,8,7,0,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0xcb24a0e21061e394818a3122082),(1,p 0xca6420e21061e314814a3122082),(2,p 0x26421014a50a1082),(2,p 0x4210)] ?_
  decide +kernel

theorem step149346 : Forces 13 101 11 [1,0,0,4,10,8,7,0,0,6,3,2] [] Required := by
  refine priced 10000 [(294,p 0xcb2620e29061082884107962882),(1765,p 0x1544841c48a1082),(1176,p 0x54842048a1082),(883,p 0x842038a1082)] ?_
  decide +kernel

theorem step149347 : Forces 13 101 11 [1,0,0,4,0,8,7,10,0,6,3,2] [] Required := by
  refine priced 10000 [(588,p 0xc98940b49c4a4c3c72905922082),(2941,p 0x4a522c529048a1082),(295,p 0xa1082)] ?_
  decide +kernel

theorem step149348 : Forces 13 101 11 [1,0,0,4,0,8,7,0,10,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x64941c420c3c72905922082),(1,p 0x42102c529048a1082),(1,p 0x10840529438a1082)] ?_
  decide +kernel

theorem step87478 : Forces 13 101 10 [1,0,0,4,0,8,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step149343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149344⟩, step149345⟩, True.intro⟩, step149346⟩, True.intro⟩, True.intro⟩, step149347⟩, step149348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42285 : Forces 13 101 9 [1,0,0,4,0,8,7,0,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step87478
  decide +kernel

theorem step42286 : Forces 13 101 9 [1,0,0,4,0,0,7,8,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931281693913c72905922082),(4,p 0x12948f2c529048a1082),(1,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step42287 : Forces 13 101 9 [1,0,0,4,0,0,7,0,8,6,3,2] [] Required := by
  refine priced 9999 [(645,p 0xc9483933c72905922082),(484,p 0xa92838f3c72905922082),(161,p 0x992838f3452905922082),(484,p 0x10840f34529048a1082)] ?_
  decide +kernel

theorem step19127 : Forces 13 101 8 [1,0,0,4,0,0,7,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step42281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42282⟩, step42283⟩, True.intro⟩, step42284⟩, step42285⟩, True.intro⟩, step42286⟩, step42287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42288 : Forces 13 101 9 [1,0,0,4,0,0,0,7,0,6,3,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d34472905962882),(1,p 0x324a504d13c62904922082),(1,p 0x264a5044f34529038e1882)] ?_
  decide +kernel

theorem step42289 : Forces 13 101 9 [1,8,0,4,0,0,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step42290 : Forces 13 101 9 [1,0,8,4,0,0,0,7,0,6,3,2] [] Required := by
  refine priced 200 [(4,p 0x193128329a241481ca3162882),(5,p 0x1931282289e314814a3122082),(13,p 0x1929282289e314814a3122082),(5,p 0x1929282289a314814a3122082),(15,p 0x44d14a50a1082),(4,p 0x1e318c)] ?_
  decide +kernel

theorem step42291 : Forces 13 101 9 [1,0,0,4,8,0,0,7,0,6,3,2] [] Required := by
  refine priced 9998 [(303,p 0x1931282a89062883106962882),(424,p 0x1931282689062883106962882),(91,p 0x1931282688e62863105962882),(121,p 0x1931282688e62863105922082),(91,p 0x1931282678c62863105922082),(425,p 0x4a5244631838a1082),(666,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step149349 : Forces 13 101 11 [1,0,0,4,0,8,0,7,0,6,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step149350 : Forces 13 101 11 [1,10,0,4,0,8,0,7,0,6,3,2] [] Required := by
  refine collision 0 2 9 12 11 ?_
  decide +kernel

theorem step149351 : Forces 13 101 11 [1,0,10,4,0,8,0,7,0,6,3,2] [] Required := by
  refine priced 10000 [(833,p 0xc98941320e61e394818a3122082),(417,p 0xc94941120e61a314814a3122082),(1250,p 0x39ce14a50a1082),(1250,p 0x39ce)] ?_
  decide +kernel

theorem step149352 : Forces 13 101 11 [1,0,0,4,10,8,0,7,0,6,3,2] [] Required := by
  refine priced 10003 [(122,p 0xc98941928e61072883906962882),(610,p 0xc98941320e61072883906962882),(122,p 0xc98941320e61072883906922082),(1707,p 0x12948739c38a1082)] ?_
  decide +kernel

theorem step321113 : Forces 13 101 13 [1,0,0,4,0,8,10,7,0,6,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step425300 : Forces 13 101 15 [1,12,0,4,0,8,10,7,0,6,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425301 : Forces 13 101 15 [1,12,14,4,0,8,10,7,0,6,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step425302 : Forces 13 101 15 [1,12,0,4,14,8,10,7,0,6,3,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step425303 : Forces 13 101 15 [1,12,0,4,0,8,10,7,14,6,3,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step388883 : Forces 13 101 14 [1,12,0,4,0,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step425300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425301⟩, True.intro⟩, step425302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321114 : Forces 13 101 13 [1,12,0,4,0,8,10,7,0,6,3,2] [] Required := by
  refine advance 0 2 ?_ step388883
  decide +kernel

theorem step388884 : Forces 13 101 14 [1,0,12,4,0,8,10,7,0,6,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e252622394814a3162882),(1,p 0x19252812938f18a4122082),(1,p 0x992940d14a40e1882)] ?_
  decide +kernel

theorem step388885 : Forces 13 101 14 [1,13,12,4,0,8,10,7,0,6,3,2] [] Required := by
  refine collision 1 3 5 8 25 ?_
  decide +kernel

theorem step388886 : Forces 13 101 14 [1,0,12,4,13,8,10,7,0,6,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step388887 : Forces 13 101 14 [1,0,12,4,0,8,10,7,13,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x22394814a3162882),(1,p 0xf18a4122082),(1,p 0xd14a40e1882)] ?_
  decide +kernel

theorem step321115 : Forces 13 101 13 [1,0,12,4,0,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step388884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step388885⟩, True.intro⟩, True.intro⟩, step388886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321116 : Forces 13 101 13 [1,0,0,4,12,8,10,7,0,6,3,2] [] Required := by
  refine priced 10 [(1,p 0xc98940949c6922082),(1,p 0x94a448a1082)] ?_
  decide +kernel

theorem step321117 : Forces 13 101 13 [1,0,0,4,0,8,10,7,12,6,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step227724 : Forces 13 101 12 [1,0,0,4,0,8,10,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step321113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step321114⟩, step321115⟩, True.intro⟩, step321116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149353 : Forces 13 101 11 [1,0,0,4,0,8,10,7,0,6,3,2] [] Required := by
  refine advance 9 12 ?_ step227724
  decide +kernel

theorem step149354 : Forces 13 101 11 [1,0,0,4,0,8,0,7,10,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step87479 : Forces 13 101 10 [1,0,0,4,0,8,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step149349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149350⟩, step149351⟩, True.intro⟩, step149352⟩, True.intro⟩, step149353⟩, True.intro⟩, step149354⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42292 : Forces 13 101 9 [1,0,0,4,0,8,0,7,0,6,3,2] [] Required := by
  refine advance 9 11 ?_ step87479
  decide +kernel

theorem step42293 : Forces 13 101 9 [1,0,0,4,0,0,8,7,0,6,3,2] [] Required := by
  refine priced 16 [(1,p 0x1931281693913c72905922082),(4,p 0x12948f2c529048a1082),(1,p 0x4a5234529438a1082)] ?_
  decide +kernel

theorem step42294 : Forces 13 101 9 [1,0,0,4,0,0,0,7,8,6,3,2] [] Required := by
  refine priced 18 [(1,p 0x4d34472905962882),(1,p 0x4d13c62904922082),(1,p 0x44f34529038e1882)] ?_
  decide +kernel

theorem step19128 : Forces 13 101 8 [1,0,0,4,0,0,0,7,0,6,3,2] [] Required := by
  refine splitGap ?_ step42288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42289⟩, step42290⟩, True.intro⟩, step42291⟩, step42292⟩, step42293⟩, True.intro⟩, step42294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19129 : Forces 13 101 8 [1,0,0,4,0,0,0,0,7,6,3,2] [] Required := by
  refine priced 10 [(1,p 0x174d13c72905922082),(1,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step8767 : Forces 13 101 7 [1,0,0,4,0,0,0,0,0,6,3,2] [] Required := by
  refine splitGap ?_ step19122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19123⟩, step19124⟩, True.intro⟩, step19125⟩, step19126⟩, step19127⟩, step19128⟩, step19129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8768 : Forces 13 101 7 [1,0,0,0,4,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d320c51e5962882),(1,p 0x196534d11cc51a4922082),(1,p 0x194d344f18c51638e1882)] ?_
  decide +kernel

theorem step42295 : Forces 13 101 9 [1,6,0,0,4,0,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step87480 : Forces 13 101 10 [1,6,8,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step87481 : Forces 13 101 10 [1,6,8,9,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step149355 : Forces 13 101 11 [1,6,8,0,4,9,0,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step149356 : Forces 13 101 11 [1,6,8,10,4,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step227725 : Forces 13 101 12 [1,6,8,0,4,9,10,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step227726 : Forces 13 101 12 [1,6,8,11,4,9,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step321118 : Forces 13 101 13 [1,6,8,0,4,9,10,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321119 : Forces 13 101 13 [1,6,8,12,4,9,10,11,0,0,3,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step321120 : Forces 13 101 13 [1,6,8,0,4,9,10,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step321121 : Forces 13 101 13 [1,6,8,0,4,9,10,11,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227727 : Forces 13 101 12 [1,6,8,0,4,9,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321120⟩, step321121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321122 : Forces 13 101 13 [1,6,8,0,4,9,10,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321123 : Forces 13 101 13 [1,6,8,12,4,9,10,0,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step321124 : Forces 13 101 13 [1,6,8,0,4,9,10,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step321125 : Forces 13 101 13 [1,6,8,0,4,9,10,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227728 : Forces 13 101 12 [1,6,8,0,4,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321124⟩, True.intro⟩, step321125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227729 : Forces 13 101 12 [1,6,8,0,4,9,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149357 : Forces 13 101 11 [1,6,8,0,4,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step227725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227727⟩, step227728⟩, step227729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227730 : Forces 13 101 12 [1,6,8,0,4,9,0,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step227731 : Forces 13 101 12 [1,6,8,11,4,9,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step321126 : Forces 13 101 13 [1,6,8,0,4,9,11,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step321127 : Forces 13 101 13 [1,6,8,12,4,9,11,10,0,0,3,2] [] Required := by
  refine collision 1 5 5 8 30 ?_
  decide +kernel

theorem step448496 : Forces 13 101 17 [1,6,8,0,4,9,11,10,12,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448497 : Forces 13 101 17 [1,6,8,16,4,9,11,10,12,0,3,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step448498 : Forces 13 101 17 [1,6,8,0,4,9,11,10,12,16,3,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step441862 : Forces 13 101 16 [1,6,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step448496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425304 : Forces 13 101 15 [1,6,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441862
  decide +kernel

theorem step388888 : Forces 13 101 14 [1,6,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425304
  decide +kernel

theorem step321128 : Forces 13 101 13 [1,6,8,0,4,9,11,10,12,0,3,2] [] Required := by
  refine advance 4 6 ?_ step388888
  decide +kernel

theorem step321129 : Forces 13 101 13 [1,6,8,0,4,9,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227732 : Forces 13 101 12 [1,6,8,0,4,9,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step321126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321128⟩, step321129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321130 : Forces 13 101 13 [1,6,8,0,4,9,0,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321131 : Forces 13 101 13 [1,6,8,12,4,9,0,10,11,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step321132 : Forces 13 101 13 [1,6,8,0,4,9,12,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321133 : Forces 13 101 13 [1,6,8,0,4,9,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227733 : Forces 13 101 12 [1,6,8,0,4,9,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321131⟩, True.intro⟩, True.intro⟩, step321132⟩, True.intro⟩, True.intro⟩, step321133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227734 : Forces 13 101 12 [1,6,8,0,4,9,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149358 : Forces 13 101 11 [1,6,8,0,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227731⟩, True.intro⟩, True.intro⟩, step227732⟩, True.intro⟩, step227733⟩, step227734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227735 : Forces 13 101 12 [1,6,8,0,4,9,0,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step227736 : Forces 13 101 12 [1,6,8,11,4,9,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step321134 : Forces 13 101 13 [1,6,8,0,4,9,11,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step321135 : Forces 13 101 13 [1,6,8,12,4,9,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step448499 : Forces 13 101 17 [1,6,8,0,4,9,11,12,10,0,3,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448500 : Forces 13 101 17 [1,6,8,16,4,9,11,12,10,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step450344 : Forces 13 101 18 [1,6,8,0,4,9,11,12,10,16,3,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450345 : Forces 13 101 18 [1,6,8,17,4,9,11,12,10,16,3,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step448501 : Forces 13 101 17 [1,6,8,0,4,9,11,12,10,16,3,2] [] Required := by
  refine splitGap ?_ step450344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441863 : Forces 13 101 16 [1,6,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step448499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425305 : Forces 13 101 15 [1,6,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step441863
  decide +kernel

theorem step388889 : Forces 13 101 14 [1,6,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step425305
  decide +kernel

theorem step321136 : Forces 13 101 13 [1,6,8,0,4,9,11,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step388889
  decide +kernel

theorem step321137 : Forces 13 101 13 [1,6,8,0,4,9,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227737 : Forces 13 101 12 [1,6,8,0,4,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step321134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321136⟩, True.intro⟩, step321137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321138 : Forces 13 101 13 [1,6,8,0,4,9,0,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step321139 : Forces 13 101 13 [1,6,8,12,4,9,0,11,10,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step321140 : Forces 13 101 13 [1,6,8,0,4,9,12,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321141 : Forces 13 101 13 [1,6,8,0,4,9,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227738 : Forces 13 101 12 [1,6,8,0,4,9,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321139⟩, True.intro⟩, True.intro⟩, step321140⟩, True.intro⟩, True.intro⟩, step321141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227739 : Forces 13 101 12 [1,6,8,0,4,9,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149359 : Forces 13 101 11 [1,6,8,0,4,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227736⟩, True.intro⟩, True.intro⟩, step227737⟩, step227738⟩, True.intro⟩, step227739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149360 : Forces 13 101 11 [1,6,8,0,4,9,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87482 : Forces 13 101 10 [1,6,8,0,4,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149356⟩, True.intro⟩, True.intro⟩, step149357⟩, step149358⟩, step149359⟩, step149360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149361 : Forces 13 101 11 [1,6,8,0,4,0,9,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step149362 : Forces 13 101 11 [1,6,8,10,4,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149363 : Forces 13 101 11 [1,6,8,0,4,10,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step227740 : Forces 13 101 12 [1,6,8,0,4,0,9,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step227741 : Forces 13 101 12 [1,6,8,11,4,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step227742 : Forces 13 101 12 [1,6,8,0,4,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321142 : Forces 13 101 13 [1,6,8,0,4,0,9,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321143 : Forces 13 101 13 [1,6,8,12,4,0,9,10,11,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step321144 : Forces 13 101 13 [1,6,8,0,4,12,9,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321145 : Forces 13 101 13 [1,6,8,0,4,0,9,10,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227743 : Forces 13 101 12 [1,6,8,0,4,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step321142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321143⟩, True.intro⟩, step321144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227744 : Forces 13 101 12 [1,6,8,0,4,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149364 : Forces 13 101 11 [1,6,8,0,4,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step227740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227741⟩, True.intro⟩, step227742⟩, True.intro⟩, True.intro⟩, step227743⟩, step227744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227745 : Forces 13 101 12 [1,6,8,0,4,0,9,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step227746 : Forces 13 101 12 [1,6,8,11,4,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step227747 : Forces 13 101 12 [1,6,8,0,4,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321146 : Forces 13 101 13 [1,6,8,0,4,0,9,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321147 : Forces 13 101 13 [1,6,8,12,4,0,9,11,10,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step321148 : Forces 13 101 13 [1,6,8,0,4,12,9,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step321149 : Forces 13 101 13 [1,6,8,0,4,0,9,11,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227748 : Forces 13 101 12 [1,6,8,0,4,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step321146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321147⟩, True.intro⟩, step321148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227749 : Forces 13 101 12 [1,6,8,0,4,0,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149365 : Forces 13 101 11 [1,6,8,0,4,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step227745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227746⟩, True.intro⟩, step227747⟩, True.intro⟩, step227748⟩, True.intro⟩, step227749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149366 : Forces 13 101 11 [1,6,8,0,4,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87483 : Forces 13 101 10 [1,6,8,0,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step149361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149362⟩, True.intro⟩, step149363⟩, True.intro⟩, step149364⟩, step149365⟩, step149366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149367 : Forces 13 101 11 [1,6,8,0,4,0,0,9,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step149368 : Forces 13 101 11 [1,6,8,10,4,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149369 : Forces 13 101 11 [1,6,8,0,4,10,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step227750 : Forces 13 101 12 [1,6,8,0,4,0,10,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step227751 : Forces 13 101 12 [1,6,8,11,4,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step227752 : Forces 13 101 12 [1,6,8,0,4,11,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321150 : Forces 13 101 13 [1,6,8,0,4,0,10,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321151 : Forces 13 101 13 [1,6,8,12,4,0,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step388890 : Forces 13 101 14 [1,6,8,0,4,12,10,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step388891 : Forces 13 101 14 [1,6,8,13,4,12,10,9,11,0,3,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step388892 : Forces 13 101 14 [1,6,8,0,4,12,10,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321152 : Forces 13 101 13 [1,6,8,0,4,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step388890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step388891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321153 : Forces 13 101 13 [1,6,8,0,4,0,10,9,11,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227753 : Forces 13 101 12 [1,6,8,0,4,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321151⟩, True.intro⟩, step321152⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227754 : Forces 13 101 12 [1,6,8,0,4,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149370 : Forces 13 101 11 [1,6,8,0,4,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step227750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227751⟩, True.intro⟩, step227752⟩, True.intro⟩, True.intro⟩, step227753⟩, step227754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227755 : Forces 13 101 12 [1,6,8,0,4,0,0,9,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step227756 : Forces 13 101 12 [1,6,8,11,4,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step227757 : Forces 13 101 12 [1,6,8,0,4,11,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321154 : Forces 13 101 13 [1,6,8,0,4,0,11,9,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321155 : Forces 13 101 13 [1,6,8,12,4,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step388893 : Forces 13 101 14 [1,6,8,0,4,12,11,9,10,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step388894 : Forces 13 101 14 [1,6,8,13,4,12,11,9,10,0,3,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step388895 : Forces 13 101 14 [1,6,8,0,4,12,11,9,10,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321156 : Forces 13 101 13 [1,6,8,0,4,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step388893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step388894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321157 : Forces 13 101 13 [1,6,8,0,4,0,11,9,10,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227758 : Forces 13 101 12 [1,6,8,0,4,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step321154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321155⟩, True.intro⟩, step321156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227759 : Forces 13 101 12 [1,6,8,0,4,0,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149371 : Forces 13 101 11 [1,6,8,0,4,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step227755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227756⟩, True.intro⟩, step227757⟩, step227758⟩, True.intro⟩, True.intro⟩, step227759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149372 : Forces 13 101 11 [1,6,8,0,4,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87484 : Forces 13 101 10 [1,6,8,0,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step149367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149368⟩, True.intro⟩, step149369⟩, step149370⟩, True.intro⟩, step149371⟩, step149372⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149373 : Forces 13 101 11 [1,6,8,0,4,0,0,0,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step149374 : Forces 13 101 11 [1,6,8,10,4,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step149375 : Forces 13 101 11 [1,6,8,0,4,10,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step227760 : Forces 13 101 12 [1,6,8,0,4,0,10,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step227761 : Forces 13 101 12 [1,6,8,11,4,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step227762 : Forces 13 101 12 [1,6,8,0,4,11,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321158 : Forces 13 101 13 [1,6,8,0,4,0,10,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321159 : Forces 13 101 13 [1,6,8,12,4,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step388896 : Forces 13 101 14 [1,6,8,0,4,12,10,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step388897 : Forces 13 101 14 [1,6,8,13,4,12,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step388898 : Forces 13 101 14 [1,6,8,0,4,12,10,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321160 : Forces 13 101 13 [1,6,8,0,4,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step388896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step388897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321161 : Forces 13 101 13 [1,6,8,0,4,0,10,11,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227763 : Forces 13 101 12 [1,6,8,0,4,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321159⟩, True.intro⟩, step321160⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227764 : Forces 13 101 12 [1,6,8,0,4,0,10,0,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149376 : Forces 13 101 11 [1,6,8,0,4,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step227760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227761⟩, True.intro⟩, step227762⟩, True.intro⟩, step227763⟩, True.intro⟩, step227764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227765 : Forces 13 101 12 [1,6,8,0,4,0,0,10,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step227766 : Forces 13 101 12 [1,6,8,11,4,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step227767 : Forces 13 101 12 [1,6,8,0,4,11,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step321162 : Forces 13 101 13 [1,6,8,0,4,0,11,10,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step321163 : Forces 13 101 13 [1,6,8,12,4,0,11,10,9,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step388899 : Forces 13 101 14 [1,6,8,0,4,12,11,10,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step388900 : Forces 13 101 14 [1,6,8,13,4,12,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step388901 : Forces 13 101 14 [1,6,8,0,4,12,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321164 : Forces 13 101 13 [1,6,8,0,4,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step388899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step388900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321165 : Forces 13 101 13 [1,6,8,0,4,0,11,10,9,12,3,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step227768 : Forces 13 101 12 [1,6,8,0,4,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step321162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321163⟩, True.intro⟩, step321164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227769 : Forces 13 101 12 [1,6,8,0,4,0,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step149377 : Forces 13 101 11 [1,6,8,0,4,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step227765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step227766⟩, True.intro⟩, step227767⟩, step227768⟩, True.intro⟩, True.intro⟩, step227769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149378 : Forces 13 101 11 [1,6,8,0,4,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step87485 : Forces 13 101 10 [1,6,8,0,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step149373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149374⟩, True.intro⟩, step149375⟩, step149376⟩, step149377⟩, True.intro⟩, step149378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87486 : Forces 13 101 10 [1,6,8,0,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step42296 : Forces 13 101 9 [1,6,8,0,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step87481⟩, True.intro⟩, step87482⟩, step87483⟩, step87484⟩, step87485⟩, step87486⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5389 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step5390 : Forces 13 101 7 [1,6,0,5,0,2,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step5391 : Forces 13 101 7 [1,0,6,5,0,2,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(15,p 0x65965324e62241481ca31a3082),(122,p 0x6595d324e62239481ca3122082),(638,p 0x6595d324e61e314818a3122082),(106,p 0x6594d320e61e314814a3122082),(304,p 0x6574d120e61e314814a3122082),(107,p 0x32ba6890730f18a4122082),(365,p 0x329a6890730d14a4122082)] ?_
  decide +kernel

theorem step5392 : Forces 13 101 7 [1,0,0,5,6,2,0,0,0,0,4,3] [] Required := by
  refine priced 10003 [(548,p 0x65965324e612728939079a3082),(205,p 0x65965120e610728739069a3082),(419,p 0x195513c739838a1082),(301,p 0x65344f1ce60a1082),(215,p 0x65321080a1082),(301,p 0x1321080a1082)] ?_
  decide +kernel

theorem step5393 : Forces 13 101 7 [1,0,0,5,0,2,6,0,0,0,4,3] [] Required := by
  refine priced 10002 [(169,p 0x65964c41c620c4c829089e3882),(43,p 0x65964c41c620c4c829079a3082),(296,p 0x6594c941c4a0c3c72904922082),(721,p 0x6594c941c420c3c72904922082),(635,p 0x14a50842038a1082),(85,p 0x294a0a1082)] ?_
  decide +kernel

theorem step26849 : Forces 13 101 9 [1,0,0,5,0,2,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110815 : Forces 13 101 11 [1,8,0,5,0,2,0,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110816 : Forces 13 101 11 [1,8,10,5,0,2,0,6,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step110817 : Forces 13 101 11 [1,8,0,5,10,2,0,6,0,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step178012 : Forces 13 101 12 [1,8,0,5,0,2,10,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step178013 : Forces 13 101 12 [1,8,11,5,0,2,10,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step178014 : Forces 13 101 12 [1,8,0,5,11,2,10,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step178015 : Forces 13 101 12 [1,8,0,5,0,2,10,6,11,0,4,3] [] Required := by
  refine priced 9997 [(370,p 0xc98a48c520628e31462649483c618830c2),(741,p 0x1931491e314824418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step178016 : Forces 13 101 12 [1,8,0,5,0,2,10,6,0,11,4,3] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step110818 : Forces 13 101 11 [1,8,0,5,0,2,10,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step178012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178013⟩, True.intro⟩, step178014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178015⟩, step178016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178017 : Forces 13 101 12 [1,8,0,5,0,2,0,6,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178018 : Forces 13 101 12 [1,8,11,5,0,2,0,6,10,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step178019 : Forces 13 101 12 [1,8,0,5,11,2,0,6,10,0,4,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step178020 : Forces 13 101 12 [1,8,0,5,0,2,11,6,10,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step178021 : Forces 13 101 12 [1,8,0,5,0,2,0,6,10,11,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110819 : Forces 13 101 11 [1,8,0,5,0,2,0,6,10,0,4,3] [] Required := by
  refine splitGap ?_ step178017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178018⟩, True.intro⟩, step178019⟩, True.intro⟩, step178020⟩, True.intro⟩, True.intro⟩, step178021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178022 : Forces 13 101 12 [1,8,0,5,0,2,0,6,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178023 : Forces 13 101 12 [1,8,11,5,0,2,0,6,0,10,4,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step178024 : Forces 13 101 12 [1,8,0,5,11,2,0,6,0,10,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a0992730839441c834618830c2),(1,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step178025 : Forces 13 101 12 [1,8,0,5,0,2,11,6,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step178026 : Forces 13 101 12 [1,8,0,5,0,2,0,6,11,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step110820 : Forces 13 101 11 [1,8,0,5,0,2,0,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step178022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178023⟩, True.intro⟩, step178024⟩, True.intro⟩, step178025⟩, True.intro⟩, step178026⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58440 : Forces 13 101 10 [1,8,0,5,0,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step110815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110816⟩, True.intro⟩, step110817⟩, True.intro⟩, step110818⟩, True.intro⟩, step110819⟩, step110820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26850 : Forces 13 101 9 [1,8,0,5,0,2,0,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58440
  decide +kernel

theorem step26851 : Forces 13 101 9 [1,0,8,5,0,2,0,6,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0x32c98941324e622394818a3122082),(416,p 0x32c94941324e61e314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step26852 : Forces 13 101 9 [1,0,0,5,8,2,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(217,p 0x32c98941324e610728839069a3082),(435,p 0x32c98941324e61072883906962882),(218,p 0x32c96941324e61072873905922082),(217,p 0x32c96941120e61072873905922082)] ?_
  decide +kernel

theorem step26853 : Forces 13 101 9 [1,0,0,5,0,2,8,6,0,0,4,3] [] Required := by
  refine priced 10004 [(574,p 0x32c98940c49c624c4c829089a3082),(246,p 0xc92948529448e1882),(655,p 0xa52838a1082),(328,p 0x38a1082),(656,p 0xa1082)] ?_
  decide +kernel

theorem step26854 : Forces 13 101 9 [1,0,0,5,0,2,0,6,8,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc4472906922082),(1,p 0x3262922d482649cc4472906922082),(1,p 0x3262922d482649cc3c62906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step58441 : Forces 13 101 10 [1,0,0,5,0,2,0,6,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step178027 : Forces 13 101 12 [1,9,0,5,0,2,0,6,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178028 : Forces 13 101 12 [1,9,11,5,0,2,0,6,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step178029 : Forces 13 101 12 [1,9,0,5,11,2,0,6,0,8,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a0992730839441c834618830c2),(1,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step407276 : Forces 13 101 15 [1,9,0,5,0,2,11,6,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step407277 : Forces 13 101 15 [1,9,14,5,0,2,11,6,0,8,4,3] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step407278 : Forces 13 101 15 [1,9,0,5,14,2,11,6,0,8,4,3] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step407279 : Forces 13 101 15 [1,9,0,5,0,2,11,6,14,8,4,3] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step355777 : Forces 13 101 14 [1,9,0,5,0,2,11,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step407276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407277⟩, True.intro⟩, step407278⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266015 : Forces 13 101 13 [1,9,0,5,0,2,11,6,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step355777
  decide +kernel

theorem step178030 : Forces 13 101 12 [1,9,0,5,0,2,11,6,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step266015
  decide +kernel

theorem step178031 : Forces 13 101 12 [1,9,0,5,0,2,0,6,11,8,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110821 : Forces 13 101 11 [1,9,0,5,0,2,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step178027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178028⟩, True.intro⟩, step178029⟩, True.intro⟩, step178030⟩, True.intro⟩, step178031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58442 : Forces 13 101 10 [1,9,0,5,0,2,0,6,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step110821
  decide +kernel

theorem step58443 : Forces 13 101 10 [1,0,9,5,0,2,0,6,0,8,4,3] [] Required := by
  refine priced 10003 [(667,p 0xc98941324e622394818a3122082),(166,p 0x5ca4a0890730d18a4122082),(834,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step58444 : Forces 13 101 10 [1,0,0,5,9,2,0,6,0,8,4,3] [] Required := by
  refine priced 9996 [(192,p 0xc98941524e612728839079a3082),(481,p 0xc98941524e61272883906962882),(192,p 0xc98941320e61072883906962882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step58445 : Forces 13 101 10 [1,0,0,5,0,2,9,6,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step58446 : Forces 13 101 10 [1,0,0,5,0,2,0,6,9,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step26855 : Forces 13 101 9 [1,0,0,5,0,2,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step58441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58442⟩, step58443⟩, True.intro⟩, step58444⟩, True.intro⟩, step58445⟩, True.intro⟩, step58446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12276 : Forces 13 101 8 [1,0,0,5,0,2,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step26849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26850⟩, step26851⟩, True.intro⟩, step26852⟩, True.intro⟩, step26853⟩, True.intro⟩, step26854⟩, step26855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5394 : Forces 13 101 7 [1,0,0,5,0,2,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12276
  decide +kernel

theorem step5395 : Forces 13 101 7 [1,0,0,5,0,2,0,0,6,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082)] ?_
  decide +kernel

theorem step26856 : Forces 13 101 9 [1,0,0,5,0,2,0,0,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step26857 : Forces 13 101 9 [1,8,0,5,0,2,0,0,0,6,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step26858 : Forces 13 101 9 [1,0,8,5,0,2,0,0,0,6,4,3] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step26859 : Forces 13 101 9 [1,0,0,5,8,2,0,0,0,6,4,3] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step26860 : Forces 13 101 9 [1,0,0,5,0,2,8,0,0,6,4,3] [] Required := by
  refine collision 5 7 9 11 10 ?_
  decide +kernel

theorem step58447 : Forces 13 101 10 [1,0,0,5,0,2,0,8,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step58448 : Forces 13 101 10 [1,9,0,5,0,2,0,8,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step58449 : Forces 13 101 10 [1,0,9,5,0,2,0,8,0,6,4,3] [] Required := by
  refine priced 10003 [(667,p 0xc98941324e622394818a3122082),(166,p 0x5ca4a0890730d18a4122082),(834,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step58450 : Forces 13 101 10 [1,0,0,5,9,2,0,8,0,6,4,3] [] Required := by
  refine priced 9996 [(192,p 0xc98941524e612728839079a3082),(481,p 0xc98941524e61272883906962882),(192,p 0xc98941320e61072883906962882),(770,p 0x38a1082)] ?_
  decide +kernel

theorem step58451 : Forces 13 101 10 [1,0,0,5,0,2,9,8,0,6,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c524c4482906922082),(1429,p 0x12948629448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step58452 : Forces 13 101 10 [1,0,0,5,0,2,0,8,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26861 : Forces 13 101 9 [1,0,0,5,0,2,0,8,0,6,4,3] [] Required := by
  refine splitGap ?_ step58447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58448⟩, step58449⟩, True.intro⟩, step58450⟩, True.intro⟩, step58451⟩, True.intro⟩, step58452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26862 : Forces 13 101 9 [1,0,0,5,0,2,0,0,8,6,4,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4c829079a3082),(128,p 0xcae59cc44829069a3082),(45,p 0xcaa51cc44729069a3082),(21,p 0xca241cc4472906922082),(12,p 0xca241cc4462904922082),(145,p 0xca241cc3c62904922082),(762,p 0xaa241cc3c62904922082),(21,p 0xaa241cc3c629048e1882),(157,p 0xaa241cc3c629038e1882),(20,p 0x9a241cc3c629038e1882),(140,p 0x8a241cc3c629038e1882),(66,p 0x22890730629438e1882),(140,p 0x2278e730629438e1882)] ?_
  decide +kernel

theorem step12277 : Forces 13 101 8 [1,0,0,5,0,2,0,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step26856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26857⟩, step26858⟩, True.intro⟩, step26859⟩, True.intro⟩, step26860⟩, step26861⟩, step26862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5396 : Forces 13 101 7 [1,0,0,5,0,2,0,0,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step12277
  decide +kernel

theorem step2009 : Forces 13 101 6 [1,0,0,5,0,2,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step5389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5390⟩, step5391⟩, True.intro⟩, step5392⟩, True.intro⟩, step5393⟩, step5394⟩, step5395⟩, step5396⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2010 : Forces 13 101 6 [1,0,0,0,5,2,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step2011 : Forces 13 101 6 [1,0,0,0,0,2,5,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step5397 : Forces 13 101 7 [1,0,0,0,0,2,0,5,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step5398 : Forces 13 101 7 [1,6,0,0,0,2,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step26863 : Forces 13 101 9 [1,0,6,0,0,2,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step110822 : Forces 13 101 11 [1,8,6,0,0,2,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step178032 : Forces 13 101 12 [1,8,6,10,0,2,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step178033 : Forces 13 101 12 [1,8,6,10,11,2,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step178034 : Forces 13 101 12 [1,8,6,10,0,2,11,5,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step178035 : Forces 13 101 12 [1,8,6,10,0,2,0,5,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step178036 : Forces 13 101 12 [1,8,6,10,0,2,0,5,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110823 : Forces 13 101 11 [1,8,6,10,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step178032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178033⟩, True.intro⟩, step178034⟩, True.intro⟩, step178035⟩, step178036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178037 : Forces 13 101 12 [1,8,6,0,10,2,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step178038 : Forces 13 101 12 [1,8,6,11,10,2,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step178039 : Forces 13 101 12 [1,8,6,0,10,2,11,5,0,0,4,3] [] Required := by
  refine priced 16 [(1,p 0xcb26250252712930949478c41862083102),(3,p 0x5494a42108),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step355778 : Forces 13 101 14 [1,8,6,0,10,2,0,5,11,0,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step355779 : Forces 13 101 14 [1,8,6,13,10,2,0,5,11,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c52462904c939841ca),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step355780 : Forces 13 101 14 [1,8,6,0,10,2,13,5,11,0,4,3] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step355781 : Forces 13 101 14 [1,8,6,0,10,2,0,5,11,13,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step266016 : Forces 13 101 13 [1,8,6,0,10,2,0,5,11,0,4,3] [] Required := by
  refine splitGap ?_ step355778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step355779⟩, True.intro⟩, True.intro⟩, step355780⟩, True.intro⟩, True.intro⟩, step355781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178040 : Forces 13 101 12 [1,8,6,0,10,2,0,5,11,0,4,3] [] Required := by
  refine advance 4 6 ?_ step266016
  decide +kernel

theorem step178041 : Forces 13 101 12 [1,8,6,0,10,2,0,5,0,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step110824 : Forces 13 101 11 [1,8,6,0,10,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step178037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178038⟩, True.intro⟩, True.intro⟩, step178039⟩, True.intro⟩, step178040⟩, step178041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110825 : Forces 13 101 11 [1,8,6,0,0,2,10,5,0,0,4,3] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step110826 : Forces 13 101 11 [1,8,6,0,0,2,0,5,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step110827 : Forces 13 101 11 [1,8,6,0,0,2,0,5,0,10,4,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step58453 : Forces 13 101 10 [1,8,6,0,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step110822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step110823⟩, step110824⟩, True.intro⟩, step110825⟩, True.intro⟩, step110826⟩, step110827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26864 : Forces 13 101 9 [1,8,6,0,0,2,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58453
  decide +kernel

theorem step26865 : Forces 13 101 9 [1,0,6,8,0,2,0,5,0,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x32c96941324e622314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step58454 : Forces 13 101 10 [1,0,6,0,8,2,0,5,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step58455 : Forces 13 101 10 [1,9,6,0,8,2,0,5,0,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step58456 : Forces 13 101 10 [1,0,6,9,8,2,0,5,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step58457 : Forces 13 101 10 [1,0,6,0,8,2,9,5,0,0,4,3] [] Required := by
  refine priced 10001 [(763,p 0x1964c4a04a4e252612928f1883162882),(254,p 0x32b94940d14830e1882),(169,p 0xca64a5014840e1882),(1102,p 0x294a0a1082)] ?_
  decide +kernel

theorem step58458 : Forces 13 101 10 [1,0,6,0,8,2,0,5,9,0,4,3] [] Required := by
  refine priced 10004 [(417,p 0x19314918a41524e612728d18831a3082),(208,p 0x19314918a41524e612728d1883122082),(417,p 0x19314918a41324e612728d1883122082),(1041,p 0xa1082)] ?_
  decide +kernel

theorem step178042 : Forces 13 101 12 [1,0,6,0,8,2,0,5,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step407280 : Forces 13 101 15 [1,11,6,0,8,2,0,5,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step407281 : Forces 13 101 15 [1,11,6,14,8,2,0,5,0,9,4,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0992730839439c8),(1,p 0x25291e39cc)] ?_
  decide +kernel

theorem step407282 : Forces 13 101 15 [1,11,6,0,8,2,14,5,0,9,4,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407283 : Forces 13 101 15 [1,11,6,0,8,2,0,5,14,9,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step355782 : Forces 13 101 14 [1,11,6,0,8,2,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step407280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step407281⟩, True.intro⟩, True.intro⟩, step407282⟩, True.intro⟩, step407283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266017 : Forces 13 101 13 [1,11,6,0,8,2,0,5,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step355782
  decide +kernel

theorem step178043 : Forces 13 101 12 [1,11,6,0,8,2,0,5,0,9,4,3] [] Required := by
  refine advance 0 2 ?_ step266017
  decide +kernel

theorem step178044 : Forces 13 101 12 [1,0,6,11,8,2,0,5,0,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step178045 : Forces 13 101 12 [1,0,6,0,8,2,11,5,0,9,4,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step178046 : Forces 13 101 12 [1,0,6,0,8,2,0,5,11,9,4,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step110828 : Forces 13 101 11 [1,0,6,0,8,2,0,5,0,9,4,3] [] Required := by
  refine splitGap ?_ step178042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step178043⟩, True.intro⟩, step178044⟩, True.intro⟩, True.intro⟩, step178045⟩, True.intro⟩, step178046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58459 : Forces 13 101 10 [1,0,6,0,8,2,0,5,0,9,4,3] [] Required := by
  refine advance 4 6 ?_ step110828
  decide +kernel

theorem step26866 : Forces 13 101 9 [1,0,6,0,8,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step58454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58455⟩, True.intro⟩, step58456⟩, True.intro⟩, True.intro⟩, step58457⟩, True.intro⟩, step58458⟩, step58459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26867 : Forces 13 101 9 [1,0,6,0,0,2,8,5,0,0,4,3] [] Required := by
  refine priced 80 [(4,p 0x32c98940c49c624c4d120831a3082),(1,p 0x32a92940949c4a4c3491083122082),(1,p 0xca64a5034910830e1882),(4,p 0x324a5234910830e1882),(1,p 0xa92948910830e1882)] ?_
  decide +kernel

theorem step26868 : Forces 13 101 9 [1,0,6,0,0,2,0,5,8,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d1883122082),(1,p 0x32629229482649cc44d1883122082)] ?_
  decide +kernel

theorem step58460 : Forces 13 101 10 [1,0,6,0,0,2,0,5,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step58461 : Forces 13 101 10 [1,9,6,0,0,2,0,5,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step58462 : Forces 13 101 10 [1,0,6,9,0,2,0,5,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step110829 : Forces 13 101 11 [1,0,6,0,9,2,0,5,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step110830 : Forces 13 101 11 [1,10,6,0,9,2,0,5,0,8,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step110831 : Forces 13 101 11 [1,0,6,10,9,2,0,5,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step110832 : Forces 13 101 11 [1,0,6,0,9,2,10,5,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step110833 : Forces 13 101 11 [1,0,6,0,9,2,0,5,10,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step58463 : Forces 13 101 10 [1,0,6,0,9,2,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step110829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step110830⟩, True.intro⟩, step110831⟩, True.intro⟩, True.intro⟩, step110832⟩, True.intro⟩, step110833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58464 : Forces 13 101 10 [1,0,6,0,0,2,9,5,0,8,4,3] [] Required := by
  refine priced 10002 [(296,p 0xc98940c49c624c4d120831a3082),(207,p 0xc98940c49c624c4cf1883122082),(1450,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step58465 : Forces 13 101 10 [1,0,6,0,0,2,0,5,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step26869 : Forces 13 101 9 [1,0,6,0,0,2,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step58460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58461⟩, True.intro⟩, step58462⟩, step58463⟩, True.intro⟩, step58464⟩, True.intro⟩, step58465⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12278 : Forces 13 101 8 [1,0,6,0,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step26863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26864⟩, True.intro⟩, step26865⟩, step26866⟩, True.intro⟩, step26867⟩, True.intro⟩, step26868⟩, step26869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5399 : Forces 13 101 7 [1,0,6,0,0,2,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12278
  decide +kernel

theorem step26870 : Forces 13 101 9 [1,0,0,6,0,2,0,5,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step110834 : Forces 13 101 11 [1,8,0,6,0,2,0,5,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178047 : Forces 13 101 12 [1,8,10,6,0,2,0,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step178048 : Forces 13 101 12 [1,8,10,6,11,2,0,5,0,0,4,3] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step178049 : Forces 13 101 12 [1,8,10,6,0,2,11,5,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step178050 : Forces 13 101 12 [1,8,10,6,0,2,0,5,11,0,4,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step178051 : Forces 13 101 12 [1,8,10,6,0,2,0,5,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step110835 : Forces 13 101 11 [1,8,10,6,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step178047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178048⟩, True.intro⟩, step178049⟩, True.intro⟩, step178050⟩, step178051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110836 : Forces 13 101 11 [1,8,0,6,10,2,0,5,0,0,4,3] [] Required := by
  refine priced 9998 [(556,p 0x1964c4a0a94730939441c834618830c2),(277,p 0x1964c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step178052 : Forces 13 101 12 [1,8,0,6,0,2,10,5,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step178053 : Forces 13 101 12 [1,8,11,6,0,2,10,5,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step178054 : Forces 13 101 12 [1,8,0,6,11,2,10,5,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step178055 : Forces 13 101 12 [1,8,0,6,0,2,10,5,11,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step178056 : Forces 13 101 12 [1,8,0,6,0,2,10,5,0,11,4,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step110837 : Forces 13 101 11 [1,8,0,6,0,2,10,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step178052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178053⟩, True.intro⟩, step178054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178055⟩, step178056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178057 : Forces 13 101 12 [1,8,0,6,0,2,0,5,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step266018 : Forces 13 101 13 [1,8,11,6,0,2,0,5,10,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step266019 : Forces 13 101 13 [1,8,11,6,12,2,0,5,10,0,4,3] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step266020 : Forces 13 101 13 [1,8,11,6,0,2,12,5,10,0,4,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step266021 : Forces 13 101 13 [1,8,11,6,0,2,0,5,10,12,4,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step178058 : Forces 13 101 12 [1,8,11,6,0,2,0,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step266018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266019⟩, True.intro⟩, step266020⟩, True.intro⟩, True.intro⟩, step266021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178059 : Forces 13 101 12 [1,8,0,6,11,2,0,5,10,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c520a92730939439c834618830c2),(536,p 0xc98a48c520992730839439c834418820c2),(178,p 0x64c52462904c939839ca34418820c2)] ?_
  decide +kernel

theorem step178060 : Forces 13 101 12 [1,8,0,6,0,2,11,5,10,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x3262922d4822394834418820c2),(715,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step178061 : Forces 13 101 12 [1,8,0,6,0,2,0,5,10,11,4,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step110838 : Forces 13 101 11 [1,8,0,6,0,2,0,5,10,0,4,3] [] Required := by
  refine splitGap ?_ step178057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178058⟩, True.intro⟩, step178059⟩, True.intro⟩, step178060⟩, True.intro⟩, True.intro⟩, step178061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178062 : Forces 13 101 12 [1,8,0,6,0,2,0,5,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178063 : Forces 13 101 12 [1,8,11,6,0,2,0,5,0,10,4,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step178064 : Forces 13 101 12 [1,8,0,6,11,2,0,5,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step266022 : Forces 13 101 13 [1,8,0,6,0,2,11,5,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step266023 : Forces 13 101 13 [1,8,12,6,0,2,11,5,0,10,4,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step266024 : Forces 13 101 13 [1,8,0,6,12,2,11,5,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step266025 : Forces 13 101 13 [1,8,0,6,0,2,11,5,12,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step178065 : Forces 13 101 12 [1,8,0,6,0,2,11,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step266022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step266023⟩, True.intro⟩, step266024⟩, True.intro⟩, True.intro⟩, True.intro⟩, step266025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178066 : Forces 13 101 12 [1,8,0,6,0,2,0,5,11,10,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110839 : Forces 13 101 11 [1,8,0,6,0,2,0,5,0,10,4,3] [] Required := by
  refine splitGap ?_ step178062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178063⟩, True.intro⟩, step178064⟩, True.intro⟩, step178065⟩, True.intro⟩, step178066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58466 : Forces 13 101 10 [1,8,0,6,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step110834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110835⟩, True.intro⟩, step110836⟩, True.intro⟩, step110837⟩, True.intro⟩, step110838⟩, step110839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26871 : Forces 13 101 9 [1,8,0,6,0,2,0,5,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step58466
  decide +kernel

theorem step26872 : Forces 13 101 9 [1,0,8,6,0,2,0,5,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0x32c98941324e622394818a3122082),(416,p 0x32c94941324e61e314818a3122082),(834,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step26873 : Forces 13 101 9 [1,0,0,6,8,2,0,5,0,0,4,3] [] Required := by
  refine priced 10001 [(217,p 0x32c98941324e610728839069a3082),(435,p 0x32c98941324e61072883906962882),(218,p 0x32c96941324e61072873905922082),(217,p 0x32c96941120e61072873905922082)] ?_
  decide +kernel

theorem step26874 : Forces 13 101 9 [1,0,0,6,0,2,8,5,0,0,4,3] [] Required := by
  refine priced 10004 [(574,p 0x32c98940c49c624c4c829089a3082),(246,p 0xc92948529448e1882),(655,p 0xa52838a1082),(328,p 0x38a1082),(656,p 0xa1082)] ?_
  decide +kernel

theorem step26875 : Forces 13 101 9 [1,0,0,6,0,2,0,5,8,0,4,3] [] Required := by
  refine priced 25 [(1,p 0x32629231482649cc4472906922082),(1,p 0x3262922d482649cc4472906922082),(1,p 0x3262922d482649cc3c62906922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step58467 : Forces 13 101 10 [1,0,0,6,0,2,0,5,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step178067 : Forces 13 101 12 [1,9,0,6,0,2,0,5,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step178068 : Forces 13 101 12 [1,9,11,6,0,2,0,5,0,8,4,3] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step178069 : Forces 13 101 12 [1,9,0,6,11,2,0,5,0,8,4,3] [] Required := by
  refine priced 20 [(1,p 0x64c4a0992730839441c834618830c2),(1,p 0x64c4a0992730839441c834418820c2)] ?_
  decide +kernel

theorem step407284 : Forces 13 101 15 [1,9,0,6,0,2,11,5,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449358 : Forces 13 101 18 [1,9,14,6,0,2,11,5,0,8,4,3] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449359 : Forces 13 101 18 [1,9,14,6,17,2,11,5,0,8,4,3] [] Required := by
  refine collision 0 4 4 7 30 ?_
  decide +kernel

theorem step449360 : Forces 13 101 18 [1,9,14,6,0,2,11,5,17,8,4,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step444974 : Forces 13 101 17 [1,9,14,6,0,2,11,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step449358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433557 : Forces 13 101 16 [1,9,14,6,0,2,11,5,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step444974
  decide +kernel

theorem step407285 : Forces 13 101 15 [1,9,14,6,0,2,11,5,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433557
  decide +kernel

theorem step407286 : Forces 13 101 15 [1,9,0,6,14,2,11,5,0,8,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step407287 : Forces 13 101 15 [1,9,0,6,0,2,11,5,14,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step355783 : Forces 13 101 14 [1,9,0,6,0,2,11,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step407284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407285⟩, True.intro⟩, step407286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266026 : Forces 13 101 13 [1,9,0,6,0,2,11,5,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step355783
  decide +kernel

theorem step178070 : Forces 13 101 12 [1,9,0,6,0,2,11,5,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step266026
  decide +kernel

theorem step178071 : Forces 13 101 12 [1,9,0,6,0,2,0,5,11,8,4,3] [] Required := by
  refine priced 8 [(1,p 0x1324e61e394834418820c2)] ?_
  decide +kernel

theorem step110840 : Forces 13 101 11 [1,9,0,6,0,2,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step178067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178068⟩, True.intro⟩, step178069⟩, True.intro⟩, step178070⟩, True.intro⟩, step178071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58468 : Forces 13 101 10 [1,9,0,6,0,2,0,5,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step110840
  decide +kernel

theorem step58469 : Forces 13 101 10 [1,0,9,6,0,2,0,5,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step58470 : Forces 13 101 10 [1,0,0,6,9,2,0,5,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step58471 : Forces 13 101 10 [1,0,0,6,0,2,9,5,0,8,4,3] [] Required := by
  refine priced 9998 [(714,p 0xc98940a49c524c4482906922082),(1429,p 0x12948629448a1082),(1428,p 0x38a1082)] ?_
  decide +kernel

theorem step58472 : Forces 13 101 10 [1,0,0,6,0,2,0,5,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step26876 : Forces 13 101 9 [1,0,0,6,0,2,0,5,0,8,4,3] [] Required := by
  refine splitGap ?_ step58467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step58468⟩, step58469⟩, True.intro⟩, step58470⟩, True.intro⟩, step58471⟩, True.intro⟩, step58472⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12279 : Forces 13 101 8 [1,0,0,6,0,2,0,5,0,0,4,3] [] Required := by
  refine splitGap ?_ step26870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step26871⟩, step26872⟩, True.intro⟩, step26873⟩, True.intro⟩, step26874⟩, True.intro⟩, step26875⟩, step26876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5400 : Forces 13 101 7 [1,0,0,6,0,2,0,5,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step12279
  decide +kernel

end Pure13L101

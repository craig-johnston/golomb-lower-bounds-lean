import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6209 : Forces 13 101 7 [1,0,5,0,0,0,0,0,2,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step6210 : Forces 13 101 7 [1,6,5,0,0,0,0,0,2,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6211 : Forces 13 101 7 [1,0,5,6,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step28861 : Forces 13 101 9 [1,0,5,0,6,0,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step114300 : Forces 13 101 11 [1,8,5,0,6,0,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step114301 : Forces 13 101 11 [1,8,5,10,6,0,0,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step182512 : Forces 13 101 12 [1,8,5,0,6,10,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182513 : Forces 13 101 12 [1,8,5,11,6,10,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step270295 : Forces 13 101 13 [1,8,5,0,6,10,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270296 : Forces 13 101 13 [1,8,5,12,6,10,11,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step270297 : Forces 13 101 13 [1,8,5,0,6,10,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step270298 : Forces 13 101 13 [1,8,5,0,6,10,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step182514 : Forces 13 101 12 [1,8,5,0,6,10,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270297⟩, True.intro⟩, step270298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182515 : Forces 13 101 12 [1,8,5,0,6,10,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182516 : Forces 13 101 12 [1,8,5,0,6,10,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114302 : Forces 13 101 11 [1,8,5,0,6,10,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182513⟩, True.intro⟩, True.intro⟩, step182514⟩, step182515⟩, True.intro⟩, step182516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182517 : Forces 13 101 12 [1,8,5,0,6,0,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182518 : Forces 13 101 12 [1,8,5,11,6,0,10,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step270299 : Forces 13 101 13 [1,8,5,0,6,11,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270300 : Forces 13 101 13 [1,8,5,12,6,11,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step270301 : Forces 13 101 13 [1,8,5,0,6,11,10,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step270302 : Forces 13 101 13 [1,8,5,0,6,11,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 8 12 21 ?_
  decide +kernel

theorem step182519 : Forces 13 101 12 [1,8,5,0,6,11,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270301⟩, True.intro⟩, step270302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182520 : Forces 13 101 12 [1,8,5,0,6,0,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182521 : Forces 13 101 12 [1,8,5,0,6,0,10,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114303 : Forces 13 101 11 [1,8,5,0,6,0,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182518⟩, True.intro⟩, step182519⟩, True.intro⟩, step182520⟩, True.intro⟩, step182521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114304 : Forces 13 101 11 [1,8,5,0,6,0,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c731468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step114305 : Forces 13 101 11 [1,8,5,0,6,0,0,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61499 : Forces 13 101 10 [1,8,5,0,6,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114301⟩, True.intro⟩, step114302⟩, step114303⟩, step114304⟩, True.intro⟩, step114305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28862 : Forces 13 101 9 [1,8,5,0,6,0,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61499
  decide +kernel

theorem step28863 : Forces 13 101 9 [1,0,5,8,6,0,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0x193149329a6418a1cc4162882),(666,p 0x193149269a2398a18c4122082)] ?_
  decide +kernel

theorem step61500 : Forces 13 101 10 [1,0,5,0,6,8,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step61501 : Forces 13 101 10 [1,9,5,0,6,8,0,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step61502 : Forces 13 101 10 [1,0,5,9,6,8,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step114306 : Forces 13 101 11 [1,0,5,0,6,8,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step270303 : Forces 13 101 13 [1,10,5,0,6,8,9,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270304 : Forces 13 101 13 [1,10,5,12,6,8,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270305 : Forces 13 101 13 [1,10,5,0,6,8,9,12,2,0,4,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step270306 : Forces 13 101 13 [1,10,5,0,6,8,9,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182522 : Forces 13 101 12 [1,10,5,0,6,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270305⟩, True.intro⟩, step270306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114307 : Forces 13 101 11 [1,10,5,0,6,8,9,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step182522
  decide +kernel

theorem step114308 : Forces 13 101 11 [1,0,5,10,6,8,9,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114309 : Forces 13 101 11 [1,0,5,0,6,8,9,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114310 : Forces 13 101 11 [1,0,5,0,6,8,9,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step61503 : Forces 13 101 10 [1,0,5,0,6,8,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114307⟩, True.intro⟩, step114308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114309⟩, True.intro⟩, step114310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61504 : Forces 13 101 10 [1,0,5,0,6,8,0,9,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61505 : Forces 13 101 10 [1,0,5,0,6,8,0,0,2,9,4,3] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step28864 : Forces 13 101 9 [1,0,5,0,6,8,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61501⟩, True.intro⟩, step61502⟩, True.intro⟩, True.intro⟩, step61503⟩, step61504⟩, True.intro⟩, step61505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61506 : Forces 13 101 10 [1,0,5,0,6,0,8,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182523 : Forces 13 101 12 [1,9,5,0,6,0,8,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182524 : Forces 13 101 12 [1,9,5,11,6,0,8,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270307 : Forces 13 101 13 [1,9,5,0,6,11,8,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270308 : Forces 13 101 13 [1,9,5,12,6,11,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step270309 : Forces 13 101 13 [1,9,5,0,6,11,8,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270310 : Forces 13 101 13 [1,9,5,0,6,11,8,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step182525 : Forces 13 101 12 [1,9,5,0,6,11,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270309⟩, True.intro⟩, step270310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182526 : Forces 13 101 12 [1,9,5,0,6,0,8,11,2,0,4,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step182527 : Forces 13 101 12 [1,9,5,0,6,0,8,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114311 : Forces 13 101 11 [1,9,5,0,6,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182524⟩, True.intro⟩, step182525⟩, True.intro⟩, step182526⟩, True.intro⟩, step182527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61507 : Forces 13 101 10 [1,9,5,0,6,0,8,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114311
  decide +kernel

theorem step61508 : Forces 13 101 10 [1,0,5,9,6,0,8,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step114312 : Forces 13 101 11 [1,0,5,0,6,9,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114313 : Forces 13 101 11 [1,10,5,0,6,9,8,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step114314 : Forces 13 101 11 [1,0,5,10,6,9,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step114315 : Forces 13 101 11 [1,0,5,0,6,9,8,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114316 : Forces 13 101 11 [1,0,5,0,6,9,8,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step61509 : Forces 13 101 10 [1,0,5,0,6,9,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114313⟩, True.intro⟩, step114314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114315⟩, True.intro⟩, step114316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61510 : Forces 13 101 10 [1,0,5,0,6,0,8,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61511 : Forces 13 101 10 [1,0,5,0,6,0,8,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28865 : Forces 13 101 9 [1,0,5,0,6,0,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61507⟩, True.intro⟩, step61508⟩, True.intro⟩, step61509⟩, True.intro⟩, step61510⟩, True.intro⟩, step61511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28866 : Forces 13 101 9 [1,0,5,0,6,0,0,8,2,0,4,3] [] Required := by
  refine priced 164 [(2,p 0x326292314832a9262911883162882),(2,p 0x326292314832a92628d1883162882),(2,p 0x32629231482e992628d1883162882),(10,p 0x326292314826990628d1883162882),(3,p 0x44d18c50e1882)] ?_
  decide +kernel

theorem step28867 : Forces 13 101 9 [1,0,5,0,6,0,0,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step13271 : Forces 13 101 8 [1,0,5,0,6,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28862⟩, True.intro⟩, step28863⟩, True.intro⟩, step28864⟩, step28865⟩, step28866⟩, True.intro⟩, step28867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6212 : Forces 13 101 7 [1,0,5,0,6,0,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13271
  decide +kernel

theorem step28868 : Forces 13 101 9 [1,0,5,0,0,6,0,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step114317 : Forces 13 101 11 [1,8,5,0,0,6,0,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step114318 : Forces 13 101 11 [1,8,5,10,0,6,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(278,p 0x1931492e992730f1ca40c51862883142),(1111,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step182528 : Forces 13 101 12 [1,8,5,0,10,6,0,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step182529 : Forces 13 101 12 [1,8,5,11,10,6,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step270311 : Forces 13 101 13 [1,8,5,0,10,6,11,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270312 : Forces 13 101 13 [1,8,5,12,10,6,11,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270313 : Forces 13 101 13 [1,8,5,0,10,6,11,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step270314 : Forces 13 101 13 [1,8,5,0,10,6,11,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step182530 : Forces 13 101 12 [1,8,5,0,10,6,11,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270313⟩, True.intro⟩, step270314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182531 : Forces 13 101 12 [1,8,5,0,10,6,0,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182532 : Forces 13 101 12 [1,8,5,0,10,6,0,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114319 : Forces 13 101 11 [1,8,5,0,10,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182529⟩, True.intro⟩, True.intro⟩, step182530⟩, step182531⟩, True.intro⟩, step182532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182533 : Forces 13 101 12 [1,8,5,0,0,6,10,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step182534 : Forces 13 101 12 [1,8,5,11,0,6,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step270315 : Forces 13 101 13 [1,8,5,0,11,6,10,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270316 : Forces 13 101 13 [1,8,5,12,11,6,10,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step270317 : Forces 13 101 13 [1,8,5,0,11,6,10,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step270318 : Forces 13 101 13 [1,8,5,0,11,6,10,0,2,12,4,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step182535 : Forces 13 101 12 [1,8,5,0,11,6,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270317⟩, True.intro⟩, step270318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182536 : Forces 13 101 12 [1,8,5,0,0,6,10,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182537 : Forces 13 101 12 [1,8,5,0,0,6,10,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114320 : Forces 13 101 11 [1,8,5,0,0,6,10,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182534⟩, step182535⟩, True.intro⟩, True.intro⟩, step182536⟩, True.intro⟩, step182537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114321 : Forces 13 101 11 [1,8,5,0,0,6,0,10,2,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61e68a41842082102),(2,p 0x1ce7162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step114322 : Forces 13 101 11 [1,8,5,0,0,6,0,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61512 : Forces 13 101 10 [1,8,5,0,0,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114318⟩, step114319⟩, True.intro⟩, step114320⟩, step114321⟩, True.intro⟩, step114322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28869 : Forces 13 101 9 [1,8,5,0,0,6,0,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61512
  decide +kernel

theorem step28870 : Forces 13 101 9 [1,0,5,8,0,6,0,0,2,0,4,3] [] Required := by
  refine priced 10002 [(238,p 0x32629265324e61e394818a31a3082),(238,p 0x32629265324e61e314818a3122082),(714,p 0x3262924d324e61e314814a3122082),(239,p 0x3262924d324e61a314814a3122082)] ?_
  decide +kernel

theorem step61513 : Forces 13 101 10 [1,0,5,0,8,6,0,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step61514 : Forces 13 101 10 [1,9,5,0,8,6,0,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step61515 : Forces 13 101 10 [1,0,5,9,8,6,0,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step114323 : Forces 13 101 11 [1,0,5,0,8,6,9,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114324 : Forces 13 101 11 [1,10,5,0,8,6,9,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step114325 : Forces 13 101 11 [1,0,5,10,8,6,9,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step114326 : Forces 13 101 11 [1,0,5,0,8,6,9,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114327 : Forces 13 101 11 [1,0,5,0,8,6,9,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step61516 : Forces 13 101 10 [1,0,5,0,8,6,9,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114324⟩, True.intro⟩, step114325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114326⟩, True.intro⟩, step114327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61517 : Forces 13 101 10 [1,0,5,0,8,6,0,9,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d1883162882)] ?_
  decide +kernel

theorem step61518 : Forces 13 101 10 [1,0,5,0,8,6,0,0,2,9,4,3] [] Required := by
  refine priced 10003 [(556,p 0x65324e610728d1883162882),(555,p 0x4d320e60e728b1483122082),(556,p 0x4d11ce60e728910830e1882)] ?_
  decide +kernel

theorem step28871 : Forces 13 101 9 [1,0,5,0,8,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61514⟩, True.intro⟩, step61515⟩, True.intro⟩, True.intro⟩, step61516⟩, step61517⟩, True.intro⟩, step61518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61519 : Forces 13 101 10 [1,0,5,0,0,6,8,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step61520 : Forces 13 101 10 [1,9,5,0,0,6,8,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step61521 : Forces 13 101 10 [1,0,5,9,0,6,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step114328 : Forces 13 101 11 [1,0,5,0,9,6,8,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114329 : Forces 13 101 11 [1,10,5,0,9,6,8,0,2,0,4,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step114330 : Forces 13 101 11 [1,0,5,10,9,6,8,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 15 ?_
  decide +kernel

theorem step114331 : Forces 13 101 11 [1,0,5,0,9,6,8,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114332 : Forces 13 101 11 [1,0,5,0,9,6,8,0,2,10,4,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step61522 : Forces 13 101 10 [1,0,5,0,9,6,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114329⟩, True.intro⟩, step114330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114331⟩, True.intro⟩, step114332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61523 : Forces 13 101 10 [1,0,5,0,0,6,8,9,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40c51c5a8c4cf1883162882),(2,p 0x3262923cd1083122082),(3,p 0x34910830e1882)] ?_
  decide +kernel

theorem step61524 : Forces 13 101 10 [1,0,5,0,0,6,8,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step28872 : Forces 13 101 9 [1,0,5,0,0,6,8,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61520⟩, True.intro⟩, step61521⟩, step61522⟩, True.intro⟩, True.intro⟩, step61523⟩, True.intro⟩, step61524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28873 : Forces 13 101 9 [1,0,5,0,0,6,0,8,2,0,4,3] [] Required := by
  refine priced 10002 [(597,p 0x32629231482a49cc4cf1883162882),(448,p 0x32629231482649cc3cd1483122082),(74,p 0x98e730d10840e1882),(1120,p 0xa1082)] ?_
  decide +kernel

theorem step28874 : Forces 13 101 9 [1,0,5,0,0,6,0,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xcae51cc4d120831a3082),(104,p 0xcae51cc4cf1c831a3082),(48,p 0xcae51cc44f1c831a3082),(19,p 0xcae41cc44f1c83162882),(200,p 0xcae41cc44d1883162882),(200,p 0xcaa41cc44d1883162882),(19,p 0xbaa41cc44d1883162882),(19,p 0xba241cc3cd1483162882),(57,p 0xba241cc3cb1483122082),(38,p 0xaa241cc3cb1483122082),(19,p 0xaa241cc34b1483122082),(915,p 0x8a239cc34910830e1882)] ?_
  decide +kernel

theorem step13272 : Forces 13 101 8 [1,0,5,0,0,6,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28869⟩, True.intro⟩, step28870⟩, step28871⟩, True.intro⟩, step28872⟩, step28873⟩, True.intro⟩, step28874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6213 : Forces 13 101 7 [1,0,5,0,0,6,0,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13272
  decide +kernel

theorem step28875 : Forces 13 101 9 [1,0,5,0,0,0,6,0,2,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f1483162882),(1,p 0x64c52499283913cd1083122082),(1,p 0x314a26420e3cd14840e1882)] ?_
  decide +kernel

theorem step114333 : Forces 13 101 11 [1,8,5,0,0,0,6,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a278a41852082902),(1,p 0x3262924c941c89e68841842082102),(1,p 0x62944c841c79a2908)] ?_
  decide +kernel

theorem step114334 : Forces 13 101 11 [1,8,5,10,0,0,6,0,2,0,4,3] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e4cf18a40a51852882942),(715,p 0x64c524a9283933c62902946)] ?_
  decide +kernel

theorem step182538 : Forces 13 101 12 [1,8,5,0,10,0,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182539 : Forces 13 101 12 [1,8,5,11,10,0,6,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270319 : Forces 13 101 13 [1,8,5,0,10,11,6,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270320 : Forces 13 101 13 [1,8,5,12,10,11,6,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270321 : Forces 13 101 13 [1,8,5,0,10,11,6,12,2,0,4,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step270322 : Forces 13 101 13 [1,8,5,0,10,11,6,0,2,12,4,3] [] Required := by
  refine collision 4 6 8 12 21 ?_
  decide +kernel

theorem step182540 : Forces 13 101 12 [1,8,5,0,10,11,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270320⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270321⟩, True.intro⟩, step270322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182541 : Forces 13 101 12 [1,8,5,0,10,0,6,11,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step182542 : Forces 13 101 12 [1,8,5,0,10,0,6,0,2,11,4,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step114335 : Forces 13 101 11 [1,8,5,0,10,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182539⟩, True.intro⟩, step182540⟩, True.intro⟩, step182541⟩, True.intro⟩, step182542⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114336 : Forces 13 101 11 [1,8,5,0,0,10,6,0,2,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e58a41842082102)] ?_
  decide +kernel

theorem step114337 : Forces 13 101 11 [1,8,5,0,0,0,6,10,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c99e68a41842082102),(3,p 0x6962108)] ?_
  decide +kernel

theorem step114338 : Forces 13 101 11 [1,8,5,0,0,0,6,0,2,10,4,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step61525 : Forces 13 101 10 [1,8,5,0,0,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114334⟩, step114335⟩, step114336⟩, True.intro⟩, step114337⟩, True.intro⟩, step114338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28876 : Forces 13 101 9 [1,8,5,0,0,0,6,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step61525
  decide +kernel

theorem step28877 : Forces 13 101 9 [1,0,5,8,0,0,6,0,2,0,4,3] [] Required := by
  refine priced 9999 [(295,p 0x32629264b41c99e39481ca3162882),(29,p 0x32629254941c99e394818a3162882),(340,p 0x3262924c941c99e394818a3162882),(29,p 0x3262924c941c99e314814a3122082),(664,p 0x3262924c941c99a294814a3122082),(29,p 0x3262924c941c79a294814a3122082),(59,p 0x172949264a0e3cb14a4122082)] ?_
  decide +kernel

theorem step61526 : Forces 13 101 10 [1,0,5,0,8,0,6,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step182543 : Forces 13 101 12 [1,9,5,0,8,0,6,0,2,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step182544 : Forces 13 101 12 [1,9,5,11,8,0,6,0,2,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step270323 : Forces 13 101 13 [1,9,5,0,8,11,6,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270324 : Forces 13 101 13 [1,9,5,12,8,11,6,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step270325 : Forces 13 101 13 [1,9,5,0,8,11,6,12,2,0,4,3] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step270326 : Forces 13 101 13 [1,9,5,0,8,11,6,0,2,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step182545 : Forces 13 101 12 [1,9,5,0,8,11,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270325⟩, True.intro⟩, step270326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182546 : Forces 13 101 12 [1,9,5,0,8,0,6,11,2,0,4,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step182547 : Forces 13 101 12 [1,9,5,0,8,0,6,0,2,11,4,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step114339 : Forces 13 101 11 [1,9,5,0,8,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step182543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182544⟩, True.intro⟩, step182545⟩, True.intro⟩, step182546⟩, True.intro⟩, step182547⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61527 : Forces 13 101 10 [1,9,5,0,8,0,6,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step114339
  decide +kernel

theorem step61528 : Forces 13 101 10 [1,0,5,9,8,0,6,0,2,0,4,3] [] Required := by
  refine priced 10000 [(667,p 0xc98a499250726418a1cc4162882),(666,p 0xc98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step114340 : Forces 13 101 11 [1,0,5,0,8,9,6,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step114341 : Forces 13 101 11 [1,10,5,0,8,9,6,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step114342 : Forces 13 101 11 [1,0,5,10,8,9,6,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step114343 : Forces 13 101 11 [1,0,5,0,8,9,6,10,2,0,4,3] [] Required := by
  refine priced 10002 [(247,p 0x326292314818a38f18831a3082),(123,p 0x19314918a40f18831a3082),(247,p 0x19314918a40f1883162882),(618,p 0xc98a48b14830e1882)] ?_
  decide +kernel

theorem step114344 : Forces 13 101 11 [1,0,5,0,8,9,6,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61529 : Forces 13 101 10 [1,0,5,0,8,9,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114341⟩, True.intro⟩, step114342⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114343⟩, True.intro⟩, step114344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61530 : Forces 13 101 10 [1,0,5,0,8,0,6,9,2,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x19314918a40c51ca92628f1883162882),(645,p 0xc98a48c520990628f1483162882),(322,p 0x18c60a1082)] ?_
  decide +kernel

theorem step61531 : Forces 13 101 10 [1,0,5,0,8,0,6,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step28878 : Forces 13 101 9 [1,0,5,0,8,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61527⟩, True.intro⟩, step61528⟩, True.intro⟩, step61529⟩, True.intro⟩, step61530⟩, True.intro⟩, step61531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61532 : Forces 13 101 10 [1,0,5,0,0,8,6,0,2,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step61533 : Forces 13 101 10 [1,9,5,0,0,8,6,0,2,0,4,3] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step61534 : Forces 13 101 10 [1,0,5,9,0,8,6,0,2,0,4,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step114345 : Forces 13 101 11 [1,0,5,0,9,8,6,0,2,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step270327 : Forces 13 101 13 [1,10,5,0,9,8,6,0,2,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step270328 : Forces 13 101 13 [1,10,5,12,9,8,6,0,2,0,4,3] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step270329 : Forces 13 101 13 [1,10,5,0,9,8,6,12,2,0,4,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step270330 : Forces 13 101 13 [1,10,5,0,9,8,6,0,2,12,4,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step182548 : Forces 13 101 12 [1,10,5,0,9,8,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step270327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step270328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step270329⟩, True.intro⟩, step270330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114346 : Forces 13 101 11 [1,10,5,0,9,8,6,0,2,0,4,3] [] Required := by
  refine advance 0 2 ?_ step182548
  decide +kernel

theorem step114347 : Forces 13 101 11 [1,0,5,10,9,8,6,0,2,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step114348 : Forces 13 101 11 [1,0,5,0,9,8,6,10,2,0,4,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48b1483122082),(1,p 0xc94a48b14830e1882)] ?_
  decide +kernel

theorem step114349 : Forces 13 101 11 [1,0,5,0,9,8,6,0,2,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step61535 : Forces 13 101 10 [1,0,5,0,9,8,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step114345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step114346⟩, True.intro⟩, step114347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step114348⟩, True.intro⟩, step114349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61536 : Forces 13 101 10 [1,0,5,0,0,8,6,9,2,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x19314918a40c51c5a8c4cf1883162882),(2,p 0x3262923cd1083122082),(3,p 0x34910830e1882)] ?_
  decide +kernel

theorem step61537 : Forces 13 101 10 [1,0,5,0,0,8,6,0,2,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c420c3cb1483122082),(1,p 0x4c941c420c3cb14830e1882)] ?_
  decide +kernel

theorem step28879 : Forces 13 101 9 [1,0,5,0,0,8,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step61532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step61533⟩, True.intro⟩, step61534⟩, step61535⟩, True.intro⟩, True.intro⟩, step61536⟩, True.intro⟩, step61537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28880 : Forces 13 101 9 [1,0,5,0,0,0,6,8,2,0,4,3] [] Required := by
  refine priced 10003 [(354,p 0x326292314818a3954cf1883162882),(133,p 0x326292314814a39344f1483162882),(221,p 0x19314918a41344f1483162882),(133,p 0x19314918a4133cb1483122082),(885,p 0x14a50f2c910830e1882)] ?_
  decide +kernel

theorem step28881 : Forces 13 101 9 [1,0,5,0,0,0,6,0,2,8,4,3] [] Required := by
  refine priced 10000 [(48,p 0xc9683954d120831a3082),(104,p 0xc9683954cf1c831a3082),(48,p 0xc96839544f1c831a3082),(19,p 0xc96839144f1c83162882),(200,p 0xc96839144d1883162882),(200,p 0xc94839144d1883162882),(19,p 0xb94839144d1883162882),(19,p 0xb9083913cd1483162882),(57,p 0xb9083913cb1483122082),(38,p 0xa9083913cb1483122082),(19,p 0xa90839134b1483122082),(915,p 0x890838f34910830e1882)] ?_
  decide +kernel

theorem step13273 : Forces 13 101 8 [1,0,5,0,0,0,6,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step28875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28876⟩, True.intro⟩, step28877⟩, step28878⟩, step28879⟩, True.intro⟩, step28880⟩, True.intro⟩, step28881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6214 : Forces 13 101 7 [1,0,5,0,0,0,6,0,2,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13273
  decide +kernel

theorem step6215 : Forces 13 101 7 [1,0,5,0,0,0,0,6,2,0,4,3] [] Required := by
  refine priced 9999 [(648,p 0x64c52462904d34cd1883162882),(185,p 0x64c52462904d344d1483122082),(278,p 0x64c52462904d334b1483122082),(46,p 0x44d2c910830e1882),(417,p 0x1134b10840e1882),(46,p 0x22318c10840e1882)] ?_
  decide +kernel

theorem step6216 : Forces 13 101 7 [1,0,5,0,0,0,0,0,2,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step2395 : Forces 13 101 6 [1,0,5,0,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step6209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6210⟩, True.intro⟩, step6211⟩, step6212⟩, step6213⟩, step6214⟩, step6215⟩, True.intro⟩, step6216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6217 : Forces 13 101 7 [1,0,0,5,0,0,0,0,2,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

theorem step6218 : Forces 13 101 7 [1,6,0,5,0,0,0,0,2,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step6219 : Forces 13 101 7 [1,0,6,5,0,0,0,0,2,0,4,3] [] Required := by
  refine priced 10000 [(493,p 0x64c524ca699e394818a3162882),(132,p 0x64c524aa699e394818a3162882),(33,p 0x64c524aa699e314818a3162882),(164,p 0x64c524aa699e314814a3122082),(296,p 0x64c524aa699a314814a3122082),(198,p 0x3262924d344d18a4122082),(197,p 0x113cd14a50e1882),(658,p 0x39ce)] ?_
  decide +kernel

theorem step6220 : Forces 13 101 7 [1,0,0,5,6,0,0,0,2,0,4,3] [] Required := by
  refine priced 20 [(2,p 0x64c524caa98e62873106962882),(1,p 0x3cd18c50a1082),(1,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step6221 : Forces 13 101 7 [1,0,0,5,0,6,0,0,2,0,4,3] [] Required := by
  refine priced 10004 [(55,p 0x64c524caa49cc4c72906962882),(361,p 0x64c524ca649cc3c72906962882),(221,p 0x64c524ba649cc3c72905922082),(388,p 0x64c524aa649cc3c72905922082),(222,p 0x64c524aa649cc3c62905922082),(27,p 0x64c52499e39cc3c629038a1082),(817,p 0xa1082)] ?_
  decide +kernel

theorem step6222 : Forces 13 101 7 [1,0,0,5,0,0,6,0,2,0,4,3] [] Required := by
  refine priced 10000 [(208,p 0x64c524c9683933c72905962882),(417,p 0x64c524b9283933c72905962882),(625,p 0x64c524a9283933c72905922082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step6223 : Forces 13 101 7 [1,0,0,5,0,0,0,6,2,0,4,3] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x44631848a1082),(111,p 0x1118c60a1082),(223,p 0x18c60a1082)] ?_
  decide +kernel

theorem step6224 : Forces 13 101 7 [1,0,0,5,0,0,0,0,2,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x194d34472905962882),(1,p 0x134d13c62904922082),(1,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step2396 : Forces 13 101 6 [1,0,0,5,0,0,0,0,2,0,4,3] [] Required := by
  refine splitGap ?_ step6217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step6218⟩, step6219⟩, True.intro⟩, step6220⟩, step6221⟩, step6222⟩, step6223⟩, True.intro⟩, step6224⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

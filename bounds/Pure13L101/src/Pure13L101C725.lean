import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31224 : Forces 13 101 9 [1,0,0,0,6,0,4,0,7,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step121343 : Forces 13 101 11 [1,8,0,0,6,0,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step193415 : Forces 13 101 12 [1,8,10,0,6,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step281879 : Forces 13 101 13 [1,8,10,11,6,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281880 : Forces 13 101 13 [1,8,10,11,6,12,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step281881 : Forces 13 101 13 [1,8,10,11,6,0,4,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281882 : Forces 13 101 13 [1,8,10,11,6,0,4,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193416 : Forces 13 101 12 [1,8,10,11,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281880⟩, True.intro⟩, step281881⟩, True.intro⟩, step281882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281883 : Forces 13 101 13 [1,8,10,0,6,11,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step281884 : Forces 13 101 13 [1,8,10,12,6,11,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step281885 : Forces 13 101 13 [1,8,10,0,6,11,4,12,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step281886 : Forces 13 101 13 [1,8,10,0,6,11,4,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193417 : Forces 13 101 12 [1,8,10,0,6,11,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step281884⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281885⟩, True.intro⟩, step281886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193418 : Forces 13 101 12 [1,8,10,0,6,0,4,11,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step193419 : Forces 13 101 12 [1,8,10,0,6,0,4,0,7,11,2,3] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step121344 : Forces 13 101 11 [1,8,10,0,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193416⟩, True.intro⟩, step193417⟩, True.intro⟩, step193418⟩, True.intro⟩, step193419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193420 : Forces 13 101 12 [1,8,0,10,6,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281887 : Forces 13 101 13 [1,8,11,10,6,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281888 : Forces 13 101 13 [1,8,11,10,6,12,4,0,7,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step281889 : Forces 13 101 13 [1,8,11,10,6,0,4,12,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step281890 : Forces 13 101 13 [1,8,11,10,6,0,4,0,7,12,2,3] [] Required := by
  refine collision 2 4 8 11 21 ?_
  decide +kernel

theorem step193421 : Forces 13 101 12 [1,8,11,10,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281888⟩, True.intro⟩, step281889⟩, True.intro⟩, step281890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281891 : Forces 13 101 13 [1,8,0,10,6,11,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281892 : Forces 13 101 13 [1,8,12,10,6,11,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step281893 : Forces 13 101 13 [1,8,0,10,6,11,4,12,7,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step281894 : Forces 13 101 13 [1,8,0,10,6,11,4,0,7,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step193422 : Forces 13 101 12 [1,8,0,10,6,11,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281893⟩, True.intro⟩, step281894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281895 : Forces 13 101 13 [1,8,0,10,6,0,4,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step281896 : Forces 13 101 13 [1,8,12,10,6,0,4,11,7,0,2,3] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step281897 : Forces 13 101 13 [1,8,0,10,6,12,4,11,7,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step281898 : Forces 13 101 13 [1,8,0,10,6,0,4,11,7,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step193423 : Forces 13 101 12 [1,8,0,10,6,0,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step281895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281896⟩, True.intro⟩, True.intro⟩, step281897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193424 : Forces 13 101 12 [1,8,0,10,6,0,4,0,7,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step121345 : Forces 13 101 11 [1,8,0,10,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193421⟩, True.intro⟩, True.intro⟩, step193422⟩, True.intro⟩, step193423⟩, True.intro⟩, step193424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193425 : Forces 13 101 12 [1,8,0,0,6,10,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step193426 : Forces 13 101 12 [1,8,11,0,6,10,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step281899 : Forces 13 101 13 [1,8,0,11,6,10,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step281900 : Forces 13 101 13 [1,8,12,11,6,10,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step281901 : Forces 13 101 13 [1,8,0,11,6,10,4,12,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step281902 : Forces 13 101 13 [1,8,0,11,6,10,4,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step193427 : Forces 13 101 12 [1,8,0,11,6,10,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281901⟩, True.intro⟩, step281902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step281903 : Forces 13 101 13 [1,8,0,0,6,10,4,11,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step281904 : Forces 13 101 13 [1,8,12,0,6,10,4,11,7,0,2,3] [] Required := by
  refine collision 1 3 4 7 20 ?_
  decide +kernel

theorem step281905 : Forces 13 101 13 [1,8,0,12,6,10,4,11,7,0,2,3] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step281906 : Forces 13 101 13 [1,8,0,0,6,10,4,11,7,12,2,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step193428 : Forces 13 101 12 [1,8,0,0,6,10,4,11,7,0,2,3] [] Required := by
  refine splitGap ?_ step281903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step281904⟩, step281905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193429 : Forces 13 101 12 [1,8,0,0,6,10,4,0,7,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121346 : Forces 13 101 11 [1,8,0,0,6,10,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193426⟩, step193427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193428⟩, True.intro⟩, step193429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121347 : Forces 13 101 11 [1,8,0,0,6,0,4,10,7,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step121348 : Forces 13 101 11 [1,8,0,0,6,0,4,0,7,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66150 : Forces 13 101 10 [1,8,0,0,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121344⟩, step121345⟩, True.intro⟩, step121346⟩, True.intro⟩, step121347⟩, True.intro⟩, step121348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31225 : Forces 13 101 9 [1,8,0,0,6,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66150
  decide +kernel

theorem step66151 : Forces 13 101 10 [1,0,8,0,6,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step193430 : Forces 13 101 12 [1,9,8,0,6,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step193431 : Forces 13 101 12 [1,9,8,11,6,0,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step193432 : Forces 13 101 12 [1,9,8,0,6,11,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step193433 : Forces 13 101 12 [1,9,8,0,6,0,4,11,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step193434 : Forces 13 101 12 [1,9,8,0,6,0,4,0,7,11,2,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step121349 : Forces 13 101 11 [1,9,8,0,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step193431⟩, True.intro⟩, step193432⟩, True.intro⟩, step193433⟩, True.intro⟩, step193434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66152 : Forces 13 101 10 [1,9,8,0,6,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121349
  decide +kernel

theorem step66153 : Forces 13 101 10 [1,0,8,9,6,0,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step121350 : Forces 13 101 11 [1,0,8,0,6,9,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step121351 : Forces 13 101 11 [1,10,8,0,6,9,4,0,7,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step121352 : Forces 13 101 11 [1,0,8,10,6,9,4,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121353 : Forces 13 101 11 [1,0,8,0,6,9,4,10,7,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step121354 : Forces 13 101 11 [1,0,8,0,6,9,4,0,7,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66154 : Forces 13 101 10 [1,0,8,0,6,9,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121351⟩, True.intro⟩, step121352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121353⟩, True.intro⟩, step121354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66155 : Forces 13 101 10 [1,0,8,0,6,0,4,9,7,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66156 : Forces 13 101 10 [1,0,8,0,6,0,4,0,7,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31226 : Forces 13 101 9 [1,0,8,0,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66152⟩, True.intro⟩, step66153⟩, True.intro⟩, step66154⟩, True.intro⟩, step66155⟩, True.intro⟩, step66156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66157 : Forces 13 101 10 [1,0,0,8,6,0,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step193435 : Forces 13 101 12 [1,9,0,8,6,0,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step281907 : Forces 13 101 13 [1,9,11,8,6,0,4,0,7,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step281908 : Forces 13 101 13 [1,9,11,8,6,12,4,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step281909 : Forces 13 101 13 [1,9,11,8,6,0,4,12,7,0,2,3] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step281910 : Forces 13 101 13 [1,9,11,8,6,0,4,0,7,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step193436 : Forces 13 101 12 [1,9,11,8,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step281907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step281908⟩, True.intro⟩, step281909⟩, True.intro⟩, step281910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193437 : Forces 13 101 12 [1,9,0,8,6,11,4,0,7,0,2,3] [] Required := by
  refine priced 9997 [(333,p 0xc98a499310712830941442083c518828c2),(778,p 0x3262924c941c420c2c418820c2),(222,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193438 : Forces 13 101 12 [1,9,0,8,6,0,4,11,7,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c9314418834518828c2)] ?_
  decide +kernel

theorem step193439 : Forces 13 101 12 [1,9,0,8,6,0,4,0,7,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step121355 : Forces 13 101 11 [1,9,0,8,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193436⟩, True.intro⟩, True.intro⟩, step193437⟩, True.intro⟩, step193438⟩, True.intro⟩, step193439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66158 : Forces 13 101 10 [1,9,0,8,6,0,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121355
  decide +kernel

theorem step66159 : Forces 13 101 10 [1,0,9,8,6,0,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66160 : Forces 13 101 10 [1,0,0,8,6,9,4,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66161 : Forces 13 101 10 [1,0,0,8,6,0,4,9,7,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66162 : Forces 13 101 10 [1,0,0,8,6,0,4,0,7,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31227 : Forces 13 101 9 [1,0,0,8,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66158⟩, step66159⟩, True.intro⟩, True.intro⟩, step66160⟩, True.intro⟩, step66161⟩, True.intro⟩, step66162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66163 : Forces 13 101 10 [1,0,0,0,6,8,4,0,7,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step193440 : Forces 13 101 12 [1,9,0,0,6,8,4,0,7,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step364757 : Forces 13 101 14 [1,9,11,0,6,8,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364758 : Forces 13 101 14 [1,9,11,13,6,8,4,0,7,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step364759 : Forces 13 101 14 [1,9,11,0,6,8,4,13,7,0,2,3] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step364760 : Forces 13 101 14 [1,9,11,0,6,8,4,0,7,13,2,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step281911 : Forces 13 101 13 [1,9,11,0,6,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364759⟩, True.intro⟩, step364760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193441 : Forces 13 101 12 [1,9,11,0,6,8,4,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281911
  decide +kernel

theorem step193442 : Forces 13 101 12 [1,9,0,11,6,8,4,0,7,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(417,p 0x3262924c941c420c24418820c2),(417,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step193443 : Forces 13 101 12 [1,9,0,0,6,8,4,11,7,0,2,3] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step193444 : Forces 13 101 12 [1,9,0,0,6,8,4,0,7,11,2,3] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step121356 : Forces 13 101 11 [1,9,0,0,6,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step193440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step193441⟩, step193442⟩, True.intro⟩, True.intro⟩, True.intro⟩, step193443⟩, True.intro⟩, step193444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66164 : Forces 13 101 10 [1,9,0,0,6,8,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121356
  decide +kernel

theorem step121357 : Forces 13 101 11 [1,0,9,0,6,8,4,0,7,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step364761 : Forces 13 101 14 [1,10,9,0,6,8,4,0,7,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step364762 : Forces 13 101 14 [1,10,9,13,6,8,4,0,7,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step364763 : Forces 13 101 14 [1,10,9,0,6,8,4,13,7,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step364764 : Forces 13 101 14 [1,10,9,0,6,8,4,0,7,13,2,3] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step281912 : Forces 13 101 13 [1,10,9,0,6,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step364761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step364762⟩, True.intro⟩, True.intro⟩, True.intro⟩, step364763⟩, True.intro⟩, step364764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step193445 : Forces 13 101 12 [1,10,9,0,6,8,4,0,7,0,2,3] [] Required := by
  refine advance 5 7 ?_ step281912
  decide +kernel

theorem step121358 : Forces 13 101 11 [1,10,9,0,6,8,4,0,7,0,2,3] [] Required := by
  refine advance 0 2 ?_ step193445
  decide +kernel

theorem step121359 : Forces 13 101 11 [1,0,9,10,6,8,4,0,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step121360 : Forces 13 101 11 [1,0,9,0,6,8,4,10,7,0,2,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step121361 : Forces 13 101 11 [1,0,9,0,6,8,4,0,7,10,2,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step66165 : Forces 13 101 10 [1,0,9,0,6,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step121357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121358⟩, True.intro⟩, step121359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step121360⟩, True.intro⟩, step121361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66166 : Forces 13 101 10 [1,0,0,9,6,8,4,0,7,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step66167 : Forces 13 101 10 [1,0,0,0,6,8,4,9,7,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629231481e5962882),(1,p 0x1931491a4922082),(1,p 0x314a1638e1882)] ?_
  decide +kernel

theorem step66168 : Forces 13 101 10 [1,0,0,0,6,8,4,0,7,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31228 : Forces 13 101 9 [1,0,0,0,6,8,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step66163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66164⟩, step66165⟩, step66166⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66167⟩, True.intro⟩, step66168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31229 : Forces 13 101 9 [1,0,0,0,6,0,4,8,7,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step31230 : Forces 13 101 9 [1,0,0,0,6,0,4,0,7,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14183 : Forces 13 101 8 [1,0,0,0,6,0,4,0,7,0,2,3] [] Required := by
  refine splitGap ?_ step31224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31225⟩, step31226⟩, step31227⟩, True.intro⟩, step31228⟩, True.intro⟩, step31229⟩, True.intro⟩, step31230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31231 : Forces 13 101 9 [1,0,0,0,6,0,4,0,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839320c51e5962882),(1,p 0x3299283911cc51a4922082),(1,p 0x26990838f18c51638e1882)] ?_
  decide +kernel

theorem step31232 : Forces 13 101 9 [1,8,0,0,6,0,4,0,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step121362 : Forces 13 101 11 [1,0,8,0,6,0,4,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f1483162882),(1,p 0x194c941c88e628d1083122082),(1,p 0x4d321071e318a14840e1882)] ?_
  decide +kernel

theorem step121363 : Forces 13 101 11 [1,10,8,0,6,0,4,0,0,7,2,3] [] Required := by
  refine priced 10000 [(3333,p 0x2e890838f18c5162106),(3334,p 0x4210)] ?_
  decide +kernel

theorem step121364 : Forces 13 101 11 [1,0,8,10,6,0,4,0,0,7,2,3] [] Required := by
  refine priced 9998 [(161,p 0xcb25a0e44831441881cc3162882),(484,p 0xcb25a0e448314398818c3162882),(161,p 0x653250722398a18c4122082),(968,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step121365 : Forces 13 101 11 [1,0,8,0,6,10,4,0,0,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xcb2620e250610828f1c83162882),(893,p 0x653210710830b14830e1882),(893,p 0x26890838910830e1882)] ?_
  decide +kernel

theorem step193446 : Forces 13 101 12 [1,0,8,0,6,0,4,10,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step193447 : Forces 13 101 12 [1,11,8,0,6,0,4,10,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step193448 : Forces 13 101 12 [1,0,8,11,6,0,4,10,0,7,2,3] [] Required := by
  refine priced 10000 [(833,p 0x64c4a05a4e44831439881cc3162882),(417,p 0x12948f18c50e1882),(417,p 0x4a5218c60e1882)] ?_
  decide +kernel

theorem step193449 : Forces 13 101 12 [1,0,8,0,6,11,4,10,0,7,2,3] [] Required := by
  refine priced 10001 [(1667,p 0xc92940d14830e1882),(555,p 0x14948b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step193450 : Forces 13 101 12 [1,0,8,0,6,0,4,10,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step121366 : Forces 13 101 11 [1,0,8,0,6,0,4,10,0,7,2,3] [] Required := by
  refine splitGap ?_ step193446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step193447⟩, True.intro⟩, step193448⟩, True.intro⟩, step193449⟩, True.intro⟩, True.intro⟩, step193450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121367 : Forces 13 101 11 [1,0,8,0,6,0,4,0,10,7,2,3] [] Required := by
  refine priced 10001 [(588,p 0x54941c78e628d14830e1882),(1177,p 0x54941c78e628b14830e1882),(588,p 0x44841c78e628b14830e1882)] ?_
  decide +kernel

theorem step66169 : Forces 13 101 10 [1,0,8,0,6,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step121362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121363⟩, True.intro⟩, step121364⟩, True.intro⟩, step121365⟩, True.intro⟩, step121366⟩, step121367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31233 : Forces 13 101 9 [1,0,8,0,6,0,4,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66169
  decide +kernel

theorem step121368 : Forces 13 101 11 [1,0,0,8,6,0,4,0,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step121369 : Forces 13 101 11 [1,10,0,8,6,0,4,0,0,7,2,3] [] Required := by
  refine priced 1 [(1,p 0x990840631818c6)] ?_
  decide +kernel

theorem step121370 : Forces 13 101 11 [1,0,10,8,6,0,4,0,0,7,2,3] [] Required := by
  refine priced 9998 [(161,p 0xcb25a0e44831441881cc3162882),(484,p 0xcb25a0e448314398818c3162882),(161,p 0x653250722398a18c4122082),(968,p 0x2a890838f18c50e1882)] ?_
  decide +kernel

theorem step121371 : Forces 13 101 11 [1,0,0,8,6,10,4,0,0,7,2,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step121372 : Forces 13 101 11 [1,0,0,8,6,0,4,10,0,7,2,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step121373 : Forces 13 101 11 [1,0,0,8,6,0,4,0,10,7,2,3] [] Required := by
  refine priced 10001 [(714,p 0x64c41c88e62873105962882),(238,p 0x4c841c78e628731058e1882),(715,p 0x44841c78e628631048a1082),(952,p 0x38a1082)] ?_
  decide +kernel

theorem step66170 : Forces 13 101 10 [1,0,0,8,6,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step121368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121369⟩, step121370⟩, True.intro⟩, True.intro⟩, step121371⟩, True.intro⟩, step121372⟩, step121373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31234 : Forces 13 101 9 [1,0,0,8,6,0,4,0,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66170
  decide +kernel

theorem step31235 : Forces 13 101 9 [1,0,0,0,6,8,4,0,0,7,2,3] [] Required := by
  refine collision 5 7 9 12 12 ?_
  decide +kernel

theorem step31236 : Forces 13 101 9 [1,0,0,0,6,0,4,8,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31237 : Forces 13 101 9 [1,0,0,0,6,0,4,0,8,7,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14184 : Forces 13 101 8 [1,0,0,0,6,0,4,0,0,7,2,3] [] Required := by
  refine splitGap ?_ step31231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31232⟩, step31233⟩, step31234⟩, True.intro⟩, step31235⟩, True.intro⟩, step31236⟩, step31237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14185 : Forces 13 101 8 [1,0,0,0,0,6,4,0,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92838941889e5962882),(1,p 0xcb2992838841879a4922082),(1,p 0x6534c841c69638e1882)] ?_
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31596 : Forces 13 101 9 [1,0,0,0,6,0,7,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step122479 : Forces 13 101 11 [1,8,0,0,6,0,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step195855 : Forces 13 101 12 [1,8,10,0,6,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step284899 : Forces 13 101 13 [1,8,10,11,6,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284900 : Forces 13 101 13 [1,8,10,11,6,12,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step284901 : Forces 13 101 13 [1,8,10,11,6,0,7,12,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step284902 : Forces 13 101 13 [1,8,10,11,6,0,7,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195856 : Forces 13 101 12 [1,8,10,11,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284900⟩, True.intro⟩, step284901⟩, True.intro⟩, step284902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195857 : Forces 13 101 12 [1,8,10,0,6,11,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step195858 : Forces 13 101 12 [1,8,10,0,6,0,7,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step195859 : Forces 13 101 12 [1,8,10,0,6,0,7,0,4,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step122480 : Forces 13 101 11 [1,8,10,0,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195856⟩, True.intro⟩, step195857⟩, True.intro⟩, step195858⟩, True.intro⟩, step195859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195860 : Forces 13 101 12 [1,8,0,10,6,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step284903 : Forces 13 101 13 [1,8,11,10,6,0,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step284904 : Forces 13 101 13 [1,8,11,10,6,12,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step284905 : Forces 13 101 13 [1,8,11,10,6,0,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284906 : Forces 13 101 13 [1,8,11,10,6,0,7,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step195861 : Forces 13 101 12 [1,8,11,10,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284904⟩, True.intro⟩, step284905⟩, True.intro⟩, step284906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284907 : Forces 13 101 13 [1,8,0,10,6,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step366460 : Forces 13 101 14 [1,8,12,10,6,11,7,0,4,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step366461 : Forces 13 101 14 [1,8,12,10,6,11,7,13,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step366462 : Forces 13 101 14 [1,8,12,10,6,11,7,0,4,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step284908 : Forces 13 101 13 [1,8,12,10,6,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step366460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366461⟩, True.intro⟩, step366462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step284909 : Forces 13 101 13 [1,8,0,10,6,11,7,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step284910 : Forces 13 101 13 [1,8,0,10,6,11,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195862 : Forces 13 101 12 [1,8,0,10,6,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284909⟩, True.intro⟩, step284910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195863 : Forces 13 101 12 [1,8,0,10,6,0,7,11,4,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c9314398834518828c2)] ?_
  decide +kernel

theorem step195864 : Forces 13 101 12 [1,8,0,10,6,0,7,0,4,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step122481 : Forces 13 101 11 [1,8,0,10,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195861⟩, True.intro⟩, True.intro⟩, step195862⟩, True.intro⟩, step195863⟩, True.intro⟩, step195864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195865 : Forces 13 101 12 [1,8,0,0,6,10,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step284911 : Forces 13 101 13 [1,8,11,0,6,10,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284912 : Forces 13 101 13 [1,8,11,12,6,10,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step284913 : Forces 13 101 13 [1,8,11,0,6,10,7,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step284914 : Forces 13 101 13 [1,8,11,0,6,10,7,0,4,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step195866 : Forces 13 101 12 [1,8,11,0,6,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284913⟩, True.intro⟩, step284914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195867 : Forces 13 101 12 [1,8,0,11,6,10,7,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step195868 : Forces 13 101 12 [1,8,0,0,6,10,7,11,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x326292314818a38f34518828c2),(454,p 0x326292314814a38f34518828c2)] ?_
  decide +kernel

theorem step195869 : Forces 13 101 12 [1,8,0,0,6,10,7,0,4,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step122482 : Forces 13 101 11 [1,8,0,0,6,10,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195866⟩, step195867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195868⟩, True.intro⟩, step195869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122483 : Forces 13 101 11 [1,8,0,0,6,0,7,10,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step122484 : Forces 13 101 11 [1,8,0,0,6,0,7,0,4,10,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step66889 : Forces 13 101 10 [1,8,0,0,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122480⟩, step122481⟩, True.intro⟩, step122482⟩, True.intro⟩, step122483⟩, True.intro⟩, step122484⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31597 : Forces 13 101 9 [1,8,0,0,6,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66889
  decide +kernel

theorem step66890 : Forces 13 101 10 [1,0,8,0,6,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step195870 : Forces 13 101 12 [1,9,8,0,6,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step195871 : Forces 13 101 12 [1,9,8,11,6,0,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step195872 : Forces 13 101 12 [1,9,8,0,6,11,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step195873 : Forces 13 101 12 [1,9,8,0,6,0,7,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step195874 : Forces 13 101 12 [1,9,8,0,6,0,7,0,4,11,2,3] [] Required := by
  refine collision 1 3 8 11 17 ?_
  decide +kernel

theorem step122485 : Forces 13 101 11 [1,9,8,0,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step195871⟩, True.intro⟩, step195872⟩, True.intro⟩, step195873⟩, True.intro⟩, step195874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66891 : Forces 13 101 10 [1,9,8,0,6,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122485
  decide +kernel

theorem step66892 : Forces 13 101 10 [1,0,8,9,6,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step122486 : Forces 13 101 11 [1,0,8,0,6,9,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step284915 : Forces 13 101 13 [1,10,8,0,6,9,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284916 : Forces 13 101 13 [1,10,8,12,6,9,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step284917 : Forces 13 101 13 [1,10,8,0,6,9,7,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step284918 : Forces 13 101 13 [1,10,8,0,6,9,7,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step195875 : Forces 13 101 12 [1,10,8,0,6,9,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284917⟩, True.intro⟩, step284918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122487 : Forces 13 101 11 [1,10,8,0,6,9,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195875
  decide +kernel

theorem step122488 : Forces 13 101 11 [1,0,8,10,6,9,7,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step122489 : Forces 13 101 11 [1,0,8,0,6,9,7,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122490 : Forces 13 101 11 [1,0,8,0,6,9,7,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66893 : Forces 13 101 10 [1,0,8,0,6,9,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122487⟩, True.intro⟩, step122488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122489⟩, True.intro⟩, step122490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66894 : Forces 13 101 10 [1,0,8,0,6,0,7,9,4,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66895 : Forces 13 101 10 [1,0,8,0,6,0,7,0,4,9,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c41c990628f1c83162882),(357,p 0x4c841c78e628d14830e1882),(1429,p 0x1321071e318a14840e1882)] ?_
  decide +kernel

theorem step31598 : Forces 13 101 9 [1,0,8,0,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66891⟩, True.intro⟩, step66892⟩, True.intro⟩, step66893⟩, True.intro⟩, step66894⟩, True.intro⟩, step66895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66896 : Forces 13 101 10 [1,0,0,8,6,0,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step195876 : Forces 13 101 12 [1,9,0,8,6,0,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step195877 : Forces 13 101 12 [1,9,11,8,6,0,7,0,4,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264a41c99062873103186),(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step284919 : Forces 13 101 13 [1,9,0,8,6,11,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284920 : Forces 13 101 13 [1,9,12,8,6,11,7,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step284921 : Forces 13 101 13 [1,9,0,8,6,11,7,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step284922 : Forces 13 101 13 [1,9,0,8,6,11,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step195878 : Forces 13 101 12 [1,9,0,8,6,11,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284921⟩, True.intro⟩, step284922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195879 : Forces 13 101 12 [1,9,0,8,6,0,7,11,4,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c9314398834518828c2)] ?_
  decide +kernel

theorem step195880 : Forces 13 101 12 [1,9,0,8,6,0,7,0,4,11,2,3] [] Required := by
  refine priced 10001 [(345,p 0x32620e4c831439882c518828c2),(1379,p 0x264a0e3c731431882c318818c2)] ?_
  decide +kernel

theorem step122491 : Forces 13 101 11 [1,9,0,8,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195877⟩, True.intro⟩, True.intro⟩, step195878⟩, True.intro⟩, step195879⟩, True.intro⟩, step195880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66897 : Forces 13 101 10 [1,9,0,8,6,0,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122491
  decide +kernel

theorem step66898 : Forces 13 101 10 [1,0,9,8,6,0,7,0,4,0,2,3] [] Required := by
  refine priced 10002 [(541,p 0x193149325a0e4c831439881cc3162882),(675,p 0xc98a493250722398a18c4162882),(135,p 0x21080a1082)] ?_
  decide +kernel

theorem step66899 : Forces 13 101 10 [1,0,0,8,6,9,7,0,4,0,2,3] [] Required := by
  refine priced 10001 [(357,p 0x19314932620e290612828941079a3082),(179,p 0x64c52499283894186962882),(714,p 0x3262924c941c58e1882)] ?_
  decide +kernel

theorem step66900 : Forces 13 101 10 [1,0,0,8,6,0,7,9,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66901 : Forces 13 101 10 [1,0,0,8,6,0,7,0,4,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31599 : Forces 13 101 9 [1,0,0,8,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66897⟩, step66898⟩, True.intro⟩, True.intro⟩, step66899⟩, True.intro⟩, step66900⟩, True.intro⟩, step66901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66902 : Forces 13 101 10 [1,0,0,0,6,8,7,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step195881 : Forces 13 101 12 [1,9,0,0,6,8,7,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step195882 : Forces 13 101 12 [1,9,11,0,6,8,7,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step284923 : Forces 13 101 13 [1,9,0,11,6,8,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step284924 : Forces 13 101 13 [1,9,12,11,6,8,7,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step284925 : Forces 13 101 13 [1,9,0,11,6,8,7,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step284926 : Forces 13 101 13 [1,9,0,11,6,8,7,0,4,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step195883 : Forces 13 101 12 [1,9,0,11,6,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step284924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284925⟩, True.intro⟩, step284926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step195884 : Forces 13 101 12 [1,9,0,0,6,8,7,11,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step195885 : Forces 13 101 12 [1,9,0,0,6,8,7,0,4,11,2,3] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122492 : Forces 13 101 11 [1,9,0,0,6,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step195881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step195882⟩, step195883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step195884⟩, True.intro⟩, step195885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66903 : Forces 13 101 10 [1,9,0,0,6,8,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122492
  decide +kernel

theorem step122493 : Forces 13 101 11 [1,0,9,0,6,8,7,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step284927 : Forces 13 101 13 [1,10,9,0,6,8,7,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step284928 : Forces 13 101 13 [1,10,9,12,6,8,7,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step284929 : Forces 13 101 13 [1,10,9,0,6,8,7,12,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step284930 : Forces 13 101 13 [1,10,9,0,6,8,7,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step195886 : Forces 13 101 12 [1,10,9,0,6,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step284927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step284928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step284929⟩, True.intro⟩, step284930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122494 : Forces 13 101 11 [1,10,9,0,6,8,7,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step195886
  decide +kernel

theorem step122495 : Forces 13 101 11 [1,0,9,10,6,8,7,0,4,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step122496 : Forces 13 101 11 [1,0,9,0,6,8,7,10,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step122497 : Forces 13 101 11 [1,0,9,0,6,8,7,0,4,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step66904 : Forces 13 101 10 [1,0,9,0,6,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122494⟩, True.intro⟩, step122495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122496⟩, True.intro⟩, step122497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66905 : Forces 13 101 10 [1,0,0,9,6,8,7,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step66906 : Forces 13 101 10 [1,0,0,0,6,8,7,9,4,0,2,3] [] Required := by
  refine priced 10002 [(247,p 0x64c524629031471e69a3082),(123,p 0x32629231481e69a3082),(247,p 0x32629231481e6962882),(618,p 0x1931491658e1882)] ?_
  decide +kernel

theorem step66907 : Forces 13 101 10 [1,0,0,0,6,8,7,0,4,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step31600 : Forces 13 101 9 [1,0,0,0,6,8,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step66902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66903⟩, step66904⟩, step66905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step66906⟩, True.intro⟩, step66907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31601 : Forces 13 101 9 [1,0,0,0,6,0,7,8,4,0,2,3] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a39324c51e6962882),(834,p 0x631838a1082),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step31602 : Forces 13 101 9 [1,0,0,0,6,0,7,0,4,8,2,3] [] Required := by
  refine priced 10000 [(357,p 0xc9883911cc51e5962882),(714,p 0x992838f1cc51e58e1882),(1072,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step14280 : Forces 13 101 8 [1,0,0,0,6,0,7,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31597⟩, step31598⟩, step31599⟩, True.intro⟩, step31600⟩, True.intro⟩, step31601⟩, True.intro⟩, step31602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14281 : Forces 13 101 8 [1,0,0,0,6,0,0,7,4,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step14282 : Forces 13 101 8 [1,0,0,0,6,0,0,0,4,7,2,3] [] Required := by
  refine priced 10000 [(102,p 0x194d320c51e7962882),(510,p 0x194d320c51e5962882),(102,p 0x174d11cc51e5962882),(102,p 0x1344f1cc51a58e1882),(919,p 0x1344f18c51638e1882),(102,p 0x113cf18c51638a1082)] ?_
  decide +kernel

theorem step14283 : Forces 13 101 8 [1,0,0,0,0,6,0,0,4,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

end Pure13L101

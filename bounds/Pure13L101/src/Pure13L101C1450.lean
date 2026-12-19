import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40445 : Forces 13 101 9 [1,5,0,0,7,0,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83950 : Forces 13 101 10 [1,5,8,0,7,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83951 : Forces 13 101 10 [1,5,8,9,7,0,4,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a493250722398a),(1,p 0x32c94a493250722398a)] ?_
  decide +kernel

theorem step83952 : Forces 13 101 10 [1,5,8,0,7,9,4,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step83953 : Forces 13 101 10 [1,5,8,0,7,0,4,9,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step144895 : Forces 13 101 11 [1,5,8,0,7,0,4,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step144896 : Forces 13 101 11 [1,5,8,10,7,0,4,0,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step144897 : Forces 13 101 11 [1,5,8,0,7,10,4,0,3,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144898 : Forces 13 101 11 [1,5,8,0,7,0,4,10,3,9,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144899 : Forces 13 101 11 [1,5,8,0,7,0,4,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83954 : Forces 13 101 10 [1,5,8,0,7,0,4,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144896⟩, True.intro⟩, step144897⟩, True.intro⟩, step144898⟩, True.intro⟩, True.intro⟩, step144899⟩, True.intro⟩
  decide +kernel

theorem step144900 : Forces 13 101 11 [1,5,8,0,7,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144901 : Forces 13 101 11 [1,5,8,10,7,0,4,0,3,0,9,2] [] Required := by
  refine priced 9998 [(1034,p 0x1931492a4a0e4c73143188),(345,p 0xc96a49325071e318a),(345,p 0x2e52924c941c398c)] ?_
  decide +kernel

theorem step144902 : Forces 13 101 11 [1,5,8,0,7,10,4,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144903 : Forces 13 101 11 [1,5,8,0,7,0,4,10,3,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144904 : Forces 13 101 11 [1,5,8,0,7,0,4,0,3,10,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step83955 : Forces 13 101 10 [1,5,8,0,7,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144901⟩, True.intro⟩, step144902⟩, True.intro⟩, step144903⟩, True.intro⟩, step144904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40446 : Forces 13 101 9 [1,5,8,0,7,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83951⟩, True.intro⟩, step83952⟩, True.intro⟩, step83953⟩, True.intro⟩, step83954⟩, step83955⟩, True.intro⟩
  decide +kernel

theorem step83956 : Forces 13 101 10 [1,5,0,8,7,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step83957 : Forces 13 101 10 [1,5,9,8,7,0,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step83958 : Forces 13 101 10 [1,5,0,8,7,9,4,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83959 : Forces 13 101 10 [1,5,0,8,7,0,4,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step83960 : Forces 13 101 10 [1,5,0,8,7,0,4,0,3,9,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step144905 : Forces 13 101 11 [1,5,0,8,7,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step144906 : Forces 13 101 11 [1,5,10,8,7,0,4,0,3,0,9,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step144907 : Forces 13 101 11 [1,5,0,8,7,10,4,0,3,0,9,2] [] Required := by
  refine priced 10002 [(278,p 0xc98a499310714830a4144a083c718838c2),(833,p 0x32629254941c420c2c418820c2),(139,p 0x2a5292)] ?_
  decide +kernel

theorem step144908 : Forces 13 101 11 [1,5,0,8,7,0,4,10,3,0,9,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e4c931431882c518828c2),(2,p 0x631818c6),(2,p 0x18c6)] ?_
  decide +kernel

theorem step144909 : Forces 13 101 11 [1,5,0,8,7,0,4,0,3,10,9,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step83961 : Forces 13 101 10 [1,5,0,8,7,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144906⟩, True.intro⟩, True.intro⟩, step144907⟩, True.intro⟩, step144908⟩, True.intro⟩, step144909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40447 : Forces 13 101 9 [1,5,0,8,7,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83957⟩, True.intro⟩, True.intro⟩, step83958⟩, True.intro⟩, step83959⟩, True.intro⟩, step83960⟩, step83961⟩, True.intro⟩
  decide +kernel

theorem step83962 : Forces 13 101 10 [1,5,0,0,7,8,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83963 : Forces 13 101 10 [1,5,9,0,7,8,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step83964 : Forces 13 101 10 [1,5,0,9,7,8,4,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83965 : Forces 13 101 10 [1,5,0,0,7,8,4,9,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step83966 : Forces 13 101 10 [1,5,0,0,7,8,4,0,3,9,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step144910 : Forces 13 101 11 [1,5,0,0,7,8,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144911 : Forces 13 101 11 [1,5,10,0,7,8,4,0,3,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step144912 : Forces 13 101 11 [1,5,0,10,7,8,4,0,3,0,9,2] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x3262924c941c4a0c2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step144913 : Forces 13 101 11 [1,5,0,0,7,8,4,10,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step144914 : Forces 13 101 11 [1,5,0,0,7,8,4,0,3,10,9,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step83967 : Forces 13 101 10 [1,5,0,0,7,8,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144911⟩, step144912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144913⟩, True.intro⟩, step144914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40448 : Forces 13 101 9 [1,5,0,0,7,8,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83963⟩, step83964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83965⟩, True.intro⟩, step83966⟩, step83967⟩, True.intro⟩
  decide +kernel

theorem step40449 : Forces 13 101 9 [1,5,0,0,7,0,4,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step83968 : Forces 13 101 10 [1,5,0,0,7,0,4,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step83969 : Forces 13 101 10 [1,5,9,0,7,0,4,0,3,8,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d431692a520e4c831478a41852082902),(238,p 0x3262d431692a520e4c731478a41852082902),(953,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step83970 : Forces 13 101 10 [1,5,0,9,7,0,4,0,3,8,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4316932520e4c731439882c518828c2),(667,p 0x3262d431692a520e44731439882c418820c2),(333,p 0x3262d431692a520e3c731439882c418820c2),(667,p 0xc5ac318c)] ?_
  decide +kernel

theorem step144915 : Forces 13 101 11 [1,5,0,0,7,9,4,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144916 : Forces 13 101 11 [1,5,10,0,7,9,4,0,3,8,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step144917 : Forces 13 101 11 [1,5,0,10,7,9,4,0,3,8,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step144918 : Forces 13 101 11 [1,5,0,0,7,9,4,10,3,8,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144919 : Forces 13 101 11 [1,5,0,0,7,9,4,0,3,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step83971 : Forces 13 101 10 [1,5,0,0,7,9,4,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144916⟩, step144917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144918⟩, True.intro⟩, True.intro⟩, step144919⟩, True.intro⟩
  decide +kernel

theorem step83972 : Forces 13 101 10 [1,5,0,0,7,0,4,9,3,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step83973 : Forces 13 101 10 [1,5,0,0,7,0,4,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step40450 : Forces 13 101 9 [1,5,0,0,7,0,4,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83969⟩, step83970⟩, True.intro⟩, step83971⟩, True.intro⟩, step83972⟩, True.intro⟩, True.intro⟩, step83973⟩, True.intro⟩
  decide +kernel

theorem step83974 : Forces 13 101 10 [1,5,0,0,7,0,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223423 : Forces 13 101 12 [1,5,9,0,7,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223424 : Forces 13 101 12 [1,5,9,11,7,0,4,0,3,0,8,2] [] Required := by
  refine priced 10002 [(227,p 0x32629254a41c99262873103186),(682,p 0x1931492a520e4c73143188),(455,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step223425 : Forces 13 101 12 [1,5,9,0,7,11,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step223426 : Forces 13 101 12 [1,5,9,0,7,0,4,11,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223427 : Forces 13 101 12 [1,5,9,0,7,0,4,0,3,11,8,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step144920 : Forces 13 101 11 [1,5,9,0,7,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223424⟩, True.intro⟩, step223425⟩, True.intro⟩, step223426⟩, True.intro⟩, step223427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83975 : Forces 13 101 10 [1,5,9,0,7,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144920
  decide +kernel

theorem step223428 : Forces 13 101 12 [1,5,0,9,7,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223429 : Forces 13 101 12 [1,5,11,9,7,0,4,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step316897 : Forces 13 101 13 [1,5,0,9,7,11,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316898 : Forces 13 101 13 [1,5,12,9,7,11,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step316899 : Forces 13 101 13 [1,5,0,9,7,11,4,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316900 : Forces 13 101 13 [1,5,0,9,7,11,4,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step223430 : Forces 13 101 12 [1,5,0,9,7,11,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316898⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316899⟩, True.intro⟩, step316900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223431 : Forces 13 101 12 [1,5,0,9,7,0,4,11,3,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step316901 : Forces 13 101 13 [1,5,0,9,7,0,4,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step316902 : Forces 13 101 13 [1,5,12,9,7,0,4,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step316903 : Forces 13 101 13 [1,5,0,9,7,12,4,0,3,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step316904 : Forces 13 101 13 [1,5,0,9,7,0,4,12,3,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step223432 : Forces 13 101 12 [1,5,0,9,7,0,4,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step316901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316902⟩, True.intro⟩, True.intro⟩, step316903⟩, True.intro⟩, step316904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144921 : Forces 13 101 11 [1,5,0,9,7,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223429⟩, True.intro⟩, True.intro⟩, step223430⟩, True.intro⟩, step223431⟩, True.intro⟩, step223432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83976 : Forces 13 101 10 [1,5,0,9,7,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144921
  decide +kernel

theorem step223433 : Forces 13 101 12 [1,5,0,0,7,9,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223434 : Forces 13 101 12 [1,5,11,0,7,9,4,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step316905 : Forces 13 101 13 [1,5,0,11,7,9,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316906 : Forces 13 101 13 [1,5,12,11,7,9,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step316907 : Forces 13 101 13 [1,5,0,11,7,9,4,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step316908 : Forces 13 101 13 [1,5,0,11,7,9,4,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223435 : Forces 13 101 12 [1,5,0,11,7,9,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316907⟩, True.intro⟩, step316908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223436 : Forces 13 101 12 [1,5,0,0,7,9,4,11,3,0,8,2] [] Required := by
  refine priced 10002 [(877,p 0x326292314814a38f34518828c2),(176,p 0x19314914a40b1c318818c2),(701,p 0x18c6)] ?_
  decide +kernel

theorem step223437 : Forces 13 101 12 [1,5,0,0,7,9,4,0,3,11,8,2] [] Required := by
  refine priced 4 [(1,p 0x992838d24318818c2)] ?_
  decide +kernel

theorem step144922 : Forces 13 101 11 [1,5,0,0,7,9,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223434⟩, step223435⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223436⟩, True.intro⟩, step223437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83977 : Forces 13 101 10 [1,5,0,0,7,9,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144922
  decide +kernel

theorem step83978 : Forces 13 101 10 [1,5,0,0,7,0,4,9,3,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40c51c992628f2c518828c2),(834,p 0xe630b1c318818c2)] ?_
  decide +kernel

theorem step83979 : Forces 13 101 10 [1,5,0,0,7,0,4,0,3,9,8,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step40451 : Forces 13 101 9 [1,5,0,0,7,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83975⟩, step83976⟩, True.intro⟩, step83977⟩, True.intro⟩, step83978⟩, True.intro⟩, step83979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18261 : Forces 13 101 8 [1,5,0,0,7,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40446⟩, step40447⟩, True.intro⟩, step40448⟩, True.intro⟩, step40449⟩, True.intro⟩, step40450⟩, step40451⟩, True.intro⟩
  decide +kernel

theorem step40452 : Forces 13 101 9 [1,5,0,0,0,7,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step83980 : Forces 13 101 10 [1,5,8,0,0,7,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83981 : Forces 13 101 10 [1,5,8,9,0,7,4,0,3,0,0,2] [] Required := by
  refine priced 6 [(1,p 0xcb262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step144923 : Forces 13 101 11 [1,5,8,0,9,7,4,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step144924 : Forces 13 101 11 [1,5,8,10,9,7,4,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step144925 : Forces 13 101 11 [1,5,8,0,9,7,4,10,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144926 : Forces 13 101 11 [1,5,8,0,9,7,4,0,3,10,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step440745 : Forces 13 101 16 [1,5,8,0,9,7,4,0,3,0,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440746 : Forces 13 101 16 [1,5,8,15,9,7,4,0,3,0,10,2] [] Required := by
  refine priced 10 [(1,p 0x64c524a9483894184a0a)] ?_
  decide +kernel

theorem step440747 : Forces 13 101 16 [1,5,8,0,9,7,4,15,3,0,10,2] [] Required := by
  refine priced 16 [(1,p 0x19314914a40a51c78c41862082902),(4,p 0x54a5242108)] ?_
  decide +kernel

theorem step450174 : Forces 13 101 18 [1,5,8,0,9,7,4,0,3,15,10,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step450175 : Forces 13 101 18 [1,5,8,17,9,7,4,0,3,15,10,2] [] Required := by
  refine collision 2 4 9 11 25 ?_
  decide +kernel

theorem step450176 : Forces 13 101 18 [1,5,8,0,9,7,4,17,3,15,10,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step447981 : Forces 13 101 17 [1,5,8,0,9,7,4,0,3,15,10,2] [] Required := by
  refine splitGap ?_ step450174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440748 : Forces 13 101 16 [1,5,8,0,9,7,4,0,3,15,10,2] [] Required := by
  refine advance 4 6 ?_ step447981
  decide +kernel

theorem step423438 : Forces 13 101 15 [1,5,8,0,9,7,4,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step440745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440746⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440747⟩, True.intro⟩, step440748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386394 : Forces 13 101 14 [1,5,8,0,9,7,4,0,3,0,10,2] [] Required := by
  refine advance 0 3 ?_ step423438
  decide +kernel

theorem step316909 : Forces 13 101 13 [1,5,8,0,9,7,4,0,3,0,10,2] [] Required := by
  refine advance 1 3 ?_ step386394
  decide +kernel

theorem step223438 : Forces 13 101 12 [1,5,8,0,9,7,4,0,3,0,10,2] [] Required := by
  refine advance 10 12 ?_ step316909
  decide +kernel

theorem step144927 : Forces 13 101 11 [1,5,8,0,9,7,4,0,3,0,10,2] [] Required := by
  refine advance 5 7 ?_ step223438
  decide +kernel

theorem step83982 : Forces 13 101 10 [1,5,8,0,9,7,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step144923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144925⟩, True.intro⟩, step144926⟩, step144927⟩, True.intro⟩
  decide +kernel

theorem step83983 : Forces 13 101 10 [1,5,8,0,0,7,4,9,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step83984 : Forces 13 101 10 [1,5,8,0,0,7,4,0,3,9,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x3262d431692a4a0e25061e68a41842082102),(334,p 0x62d625081a2108),(333,p 0x316b1a2108),(333,p 0xc5ac314a)] ?_
  decide +kernel

theorem step83985 : Forces 13 101 10 [1,5,8,0,0,7,4,0,3,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step40453 : Forces 13 101 9 [1,5,8,0,0,7,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83981⟩, step83982⟩, True.intro⟩, True.intro⟩, step83983⟩, True.intro⟩, step83984⟩, step83985⟩, True.intro⟩
  decide +kernel

theorem step40454 : Forces 13 101 9 [1,5,0,8,0,7,4,0,3,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a520e25061e39482c418820c2),(1,p 0x6593149264a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step83986 : Forces 13 101 10 [1,5,0,0,8,7,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83987 : Forces 13 101 10 [1,5,9,0,8,7,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step83988 : Forces 13 101 10 [1,5,0,9,8,7,4,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step83989 : Forces 13 101 10 [1,5,0,0,8,7,4,9,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step144928 : Forces 13 101 11 [1,5,0,0,8,7,4,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step144929 : Forces 13 101 11 [1,5,10,0,8,7,4,0,3,9,0,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step144930 : Forces 13 101 11 [1,5,0,10,8,7,4,0,3,9,0,2] [] Required := by
  refine priced 10003 [(952,p 0x64c5a862d254a41c4a0c2c418820c2),(477,p 0x3262d431692a4a0e2c418820c2),(1428,p 0x5ad6)] ?_
  decide +kernel

theorem step144931 : Forces 13 101 11 [1,5,0,0,8,7,4,10,3,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step144932 : Forces 13 101 11 [1,5,0,0,8,7,4,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83990 : Forces 13 101 10 [1,5,0,0,8,7,4,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144929⟩, step144930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144931⟩, True.intro⟩, True.intro⟩, step144932⟩, True.intro⟩
  decide +kernel

theorem step83991 : Forces 13 101 10 [1,5,0,0,8,7,4,0,3,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step40455 : Forces 13 101 9 [1,5,0,0,8,7,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83987⟩, step83988⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83989⟩, True.intro⟩, step83990⟩, step83991⟩, True.intro⟩
  decide +kernel

theorem step40456 : Forces 13 101 9 [1,5,0,0,0,7,4,8,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step40457 : Forces 13 101 9 [1,5,0,0,0,7,4,0,3,8,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step83992 : Forces 13 101 10 [1,5,0,0,0,7,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step316910 : Forces 13 101 13 [1,5,9,0,0,7,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step316911 : Forces 13 101 13 [1,5,9,12,0,7,4,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step386395 : Forces 13 101 14 [1,5,9,0,12,7,4,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447982 : Forces 13 101 17 [1,5,9,13,12,7,4,0,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447983 : Forces 13 101 17 [1,5,9,13,12,7,4,16,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step447984 : Forces 13 101 17 [1,5,9,13,12,7,4,0,3,16,8,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step440749 : Forces 13 101 16 [1,5,9,13,12,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step447982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447983⟩, True.intro⟩, step447984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423439 : Forces 13 101 15 [1,5,9,13,12,7,4,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step440749
  decide +kernel

theorem step386396 : Forces 13 101 14 [1,5,9,13,12,7,4,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step423439
  decide +kernel

theorem step386397 : Forces 13 101 14 [1,5,9,0,12,7,4,13,3,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x54a5242108),(1,p 0x2108)] ?_
  decide +kernel

theorem step386398 : Forces 13 101 14 [1,5,9,0,12,7,4,0,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step316912 : Forces 13 101 13 [1,5,9,0,12,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386397⟩, True.intro⟩, step386398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316913 : Forces 13 101 13 [1,5,9,0,0,7,4,12,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316914 : Forces 13 101 13 [1,5,9,0,0,7,4,0,3,12,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223439 : Forces 13 101 12 [1,5,9,0,0,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316911⟩, step316912⟩, True.intro⟩, True.intro⟩, step316913⟩, True.intro⟩, step316914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144933 : Forces 13 101 11 [1,5,9,0,0,7,4,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step223439
  decide +kernel

theorem step83993 : Forces 13 101 10 [1,5,9,0,0,7,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144933
  decide +kernel

theorem step83994 : Forces 13 101 10 [1,5,0,9,0,7,4,0,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step316915 : Forces 13 101 13 [1,5,0,0,9,7,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386399 : Forces 13 101 14 [1,5,12,0,9,7,4,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423440 : Forces 13 101 15 [1,5,12,13,9,7,4,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step423441 : Forces 13 101 15 [1,5,12,13,9,7,4,14,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step423442 : Forces 13 101 15 [1,5,12,13,9,7,4,0,3,14,8,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step386400 : Forces 13 101 14 [1,5,12,13,9,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423441⟩, True.intro⟩, step423442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386401 : Forces 13 101 14 [1,5,12,0,9,7,4,13,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386402 : Forces 13 101 14 [1,5,12,0,9,7,4,0,3,13,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step316916 : Forces 13 101 13 [1,5,12,0,9,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386400⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386401⟩, True.intro⟩, step386402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386403 : Forces 13 101 14 [1,5,0,12,9,7,4,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step386404 : Forces 13 101 14 [1,5,13,12,9,7,4,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step386405 : Forces 13 101 14 [1,5,0,12,9,7,4,13,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386406 : Forces 13 101 14 [1,5,0,12,9,7,4,0,3,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step316917 : Forces 13 101 13 [1,5,0,12,9,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step386404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386405⟩, True.intro⟩, step386406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316918 : Forces 13 101 13 [1,5,0,0,9,7,4,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step316919 : Forces 13 101 13 [1,5,0,0,9,7,4,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223440 : Forces 13 101 12 [1,5,0,0,9,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316916⟩, step316917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316918⟩, True.intro⟩, step316919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144934 : Forces 13 101 11 [1,5,0,0,9,7,4,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step223440
  decide +kernel

theorem step83995 : Forces 13 101 10 [1,5,0,0,9,7,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144934
  decide +kernel

theorem step83996 : Forces 13 101 10 [1,5,0,0,0,7,4,9,3,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x64c524529044d24418820c2),(1428,p 0x59218c6)] ?_
  decide +kernel

theorem step83997 : Forces 13 101 10 [1,5,0,0,0,7,4,0,3,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x54941c4a0c3cd24418820c2),(555,p 0x4c941c420c3cd24418820c2),(1111,p 0x26420e34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step40458 : Forces 13 101 9 [1,5,0,0,0,7,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83993⟩, step83994⟩, step83995⟩, True.intro⟩, True.intro⟩, step83996⟩, True.intro⟩, step83997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18262 : Forces 13 101 8 [1,5,0,0,0,7,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40453⟩, step40454⟩, step40455⟩, True.intro⟩, True.intro⟩, step40456⟩, True.intro⟩, step40457⟩, step40458⟩, True.intro⟩
  decide +kernel

theorem step18263 : Forces 13 101 8 [1,5,0,0,0,0,4,7,3,0,0,2] [] Required := by
  refine priced 73 [(3,p 0xcb26292314818a3934d12c518828c2),(3,p 0xcb26292314816a39344f2c518828c2),(1,p 0xc94a5112cb24318818c2),(2,p 0xc94a5112c91c318818c2),(1,p 0xc94a50f2c91c318818c2),(2,p 0x18b58d2c91c318818c2),(2,p 0xc5ac2108)] ?_
  decide +kernel

theorem step18264 : Forces 13 101 8 [1,5,0,0,0,0,4,0,3,7,0,2] [] Required := by
  refine priced 10002 [(208,p 0xc98b50c5a4a9483933cf2c418820c2),(625,p 0xc98b50c5a4a9483913cf2c418820c2),(209,p 0xc98b50c5a4a9483913cd2c418820c2),(625,p 0xc98b50c5a4992838f3cb24318818c2),(208,p 0x34529418c6)] ?_
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42837 : Forces 13 101 9 [1,0,7,6,0,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42838 : Forces 13 101 9 [1,8,7,6,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step42839 : Forces 13 101 9 [1,0,7,6,8,0,4,0,0,0,3,2] [] Required := by
  refine priced 200 [(8,p 0x32cb2620e4c831441881cc3162882),(2,p 0x32caa4a0e448314398818c3162882),(13,p 0x19653250722398a18c4162882),(4,p 0x329a2420e1cc60e1882)] ?_
  decide +kernel

theorem step88915 : Forces 13 101 10 [1,0,7,6,0,8,4,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step88916 : Forces 13 101 10 [1,9,7,6,0,8,4,0,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6594c941c420c3c62902946),(1,p 0x329a6420e21061a2948),(1,p 0x4a52)] ?_
  decide +kernel

theorem step88917 : Forces 13 101 10 [1,0,7,6,9,8,4,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step88918 : Forces 13 101 10 [1,0,7,6,0,8,4,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step88919 : Forces 13 101 10 [1,0,7,6,0,8,4,0,9,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e394814a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step88920 : Forces 13 101 10 [1,0,7,6,0,8,4,0,0,9,3,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step42840 : Forces 13 101 9 [1,0,7,6,0,8,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step88915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88916⟩, True.intro⟩, True.intro⟩, step88917⟩, True.intro⟩, True.intro⟩, step88918⟩, step88919⟩, step88920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88921 : Forces 13 101 10 [1,0,7,6,0,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a2394814a3162882),(1,p 0x196494a04a4e44f18a4122082),(1,p 0xca64a503cd14a40e1882)] ?_
  decide +kernel

theorem step88922 : Forces 13 101 10 [1,9,7,6,0,0,4,8,0,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x32992940949c89a2948),(1,p 0x32992940949c8962948),(1,p 0x194c94a07962948),(1,p 0x2529162948)] ?_
  decide +kernel

theorem step151519 : Forces 13 101 11 [1,0,7,6,9,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step151520 : Forces 13 101 11 [1,10,7,6,9,0,4,8,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step151521 : Forces 13 101 11 [1,0,7,6,9,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151522 : Forces 13 101 11 [1,0,7,6,9,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151523 : Forces 13 101 11 [1,0,7,6,9,0,4,8,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step88923 : Forces 13 101 10 [1,0,7,6,9,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151520⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151521⟩, True.intro⟩, True.intro⟩, step151522⟩, step151523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88924 : Forces 13 101 10 [1,0,7,6,0,9,4,8,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step151524 : Forces 13 101 11 [1,0,7,6,0,0,4,8,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step151525 : Forces 13 101 11 [1,10,7,6,0,0,4,8,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step151526 : Forces 13 101 11 [1,0,7,6,10,0,4,8,9,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441881cc3162882),(277,p 0xc98a48c520628e4c8314398818c3162882)] ?_
  decide +kernel

theorem step151527 : Forces 13 101 11 [1,0,7,6,0,10,4,8,9,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x64c524629031472241481ca3162882),(527,p 0x32629229481e314814a3122082),(1315,p 0xa1082)] ?_
  decide +kernel

theorem step151528 : Forces 13 101 11 [1,0,7,6,0,0,4,8,9,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step88925 : Forces 13 101 10 [1,0,7,6,0,0,4,8,9,0,3,2] [] Required := by
  refine splitGap ?_ step151524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151525⟩, True.intro⟩, True.intro⟩, step151526⟩, step151527⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88926 : Forces 13 101 10 [1,0,7,6,0,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42841 : Forces 13 101 9 [1,0,7,6,0,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88922⟩, True.intro⟩, True.intro⟩, step88923⟩, step88924⟩, True.intro⟩, True.intro⟩, step88925⟩, step88926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88927 : Forces 13 101 10 [1,0,7,6,0,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a2394814a3162882),(1,p 0x193149264a0e44f18a4122082),(1,p 0x314a26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step231477 : Forces 13 101 12 [1,9,7,6,0,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step231478 : Forces 13 101 12 [1,9,7,6,11,0,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step325833 : Forces 13 101 13 [1,9,7,6,0,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step325834 : Forces 13 101 13 [1,9,7,6,12,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 4 4 6 23 ?_
  decide +kernel

theorem step325835 : Forces 13 101 13 [1,9,7,6,0,11,4,12,8,0,3,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step325836 : Forces 13 101 13 [1,9,7,6,0,11,4,0,8,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step231479 : Forces 13 101 12 [1,9,7,6,0,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325834⟩, True.intro⟩, True.intro⟩, step325835⟩, True.intro⟩, step325836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231480 : Forces 13 101 12 [1,9,7,6,0,0,4,11,8,0,3,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step231481 : Forces 13 101 12 [1,9,7,6,0,0,4,0,8,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step151529 : Forces 13 101 11 [1,9,7,6,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231478⟩, step231479⟩, True.intro⟩, step231480⟩, True.intro⟩, step231481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88928 : Forces 13 101 10 [1,9,7,6,0,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151529
  decide +kernel

theorem step88929 : Forces 13 101 10 [1,0,7,6,9,0,4,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step88930 : Forces 13 101 10 [1,0,7,6,0,9,4,0,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step88931 : Forces 13 101 10 [1,0,7,6,0,0,4,9,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step88932 : Forces 13 101 10 [1,0,7,6,0,0,4,0,8,9,3,2] [] Required := by
  refine priced 10001 [(182,p 0x64c41ca9e39481ca3162882),(182,p 0x64a41c89e394818a3122082),(272,p 0x54941c89e394818a3122082),(1455,p 0x26420e3cd14a40e1882)] ?_
  decide +kernel

theorem step42842 : Forces 13 101 9 [1,0,7,6,0,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88928⟩, True.intro⟩, True.intro⟩, step88929⟩, step88930⟩, True.intro⟩, step88931⟩, True.intro⟩, step88932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42843 : Forces 13 101 9 [1,0,7,6,0,0,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step19255 : Forces 13 101 8 [1,0,7,6,0,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42838⟩, True.intro⟩, True.intro⟩, step42839⟩, step42840⟩, True.intro⟩, step42841⟩, step42842⟩, step42843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42844 : Forces 13 101 9 [1,0,0,6,7,0,4,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step151530 : Forces 13 101 11 [1,8,0,6,7,0,4,0,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step151531 : Forces 13 101 11 [1,8,10,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step231482 : Forces 13 101 12 [1,8,0,6,7,10,4,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step231483 : Forces 13 101 12 [1,8,11,6,7,10,4,0,0,0,3,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step325837 : Forces 13 101 13 [1,8,0,6,7,10,4,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325838 : Forces 13 101 13 [1,8,12,6,7,10,4,11,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step325839 : Forces 13 101 13 [1,8,0,6,7,10,4,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step325840 : Forces 13 101 13 [1,8,0,6,7,10,4,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231484 : Forces 13 101 12 [1,8,0,6,7,10,4,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step325837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325839⟩, step325840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325841 : Forces 13 101 13 [1,8,0,6,7,10,4,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325842 : Forces 13 101 13 [1,8,12,6,7,10,4,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step325843 : Forces 13 101 13 [1,8,0,6,7,10,4,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step325844 : Forces 13 101 13 [1,8,0,6,7,10,4,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step231485 : Forces 13 101 12 [1,8,0,6,7,10,4,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step325841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325843⟩, True.intro⟩, step325844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231486 : Forces 13 101 12 [1,8,0,6,7,10,4,0,0,11,3,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step151532 : Forces 13 101 11 [1,8,0,6,7,10,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step231482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step231484⟩, step231485⟩, step231486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231487 : Forces 13 101 12 [1,8,0,6,7,0,4,10,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step325845 : Forces 13 101 13 [1,8,11,6,7,0,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step325846 : Forces 13 101 13 [1,8,11,6,7,12,4,10,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step325847 : Forces 13 101 13 [1,8,11,6,7,0,4,10,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step325848 : Forces 13 101 13 [1,8,11,6,7,0,4,10,0,12,3,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step231488 : Forces 13 101 12 [1,8,11,6,7,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325846⟩, True.intro⟩, True.intro⟩, step325847⟩, step325848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325849 : Forces 13 101 13 [1,8,0,6,7,11,4,10,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step325850 : Forces 13 101 13 [1,8,12,6,7,11,4,10,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step325851 : Forces 13 101 13 [1,8,0,6,7,11,4,10,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step325852 : Forces 13 101 13 [1,8,0,6,7,11,4,10,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231489 : Forces 13 101 12 [1,8,0,6,7,11,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step325849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325851⟩, step325852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325853 : Forces 13 101 13 [1,8,0,6,7,0,4,10,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325854 : Forces 13 101 13 [1,8,12,6,7,0,4,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step325855 : Forces 13 101 13 [1,8,0,6,7,12,4,10,11,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step325856 : Forces 13 101 13 [1,8,0,6,7,0,4,10,11,12,3,2] [] Required := by
  refine priced 100 [(1,p 0x4c831441883c718828c2),(8,p 0x4c831439882c518828c2),(1,p 0x44831439882c518828c2),(1,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step231490 : Forces 13 101 12 [1,8,0,6,7,0,4,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step325853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325854⟩, True.intro⟩, True.intro⟩, step325855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231491 : Forces 13 101 12 [1,8,0,6,7,0,4,10,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step151533 : Forces 13 101 11 [1,8,0,6,7,0,4,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step231487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231488⟩, True.intro⟩, True.intro⟩, step231489⟩, True.intro⟩, True.intro⟩, step231490⟩, step231491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step231492 : Forces 13 101 12 [1,8,0,6,7,0,4,0,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231493 : Forces 13 101 12 [1,8,11,6,7,0,4,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step325857 : Forces 13 101 13 [1,8,0,6,7,11,4,0,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325858 : Forces 13 101 13 [1,8,12,6,7,11,4,0,10,0,3,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step325859 : Forces 13 101 13 [1,8,0,6,7,11,4,12,10,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step325860 : Forces 13 101 13 [1,8,0,6,7,11,4,0,10,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231494 : Forces 13 101 12 [1,8,0,6,7,11,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step325857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325859⟩, True.intro⟩, step325860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325861 : Forces 13 101 13 [1,8,0,6,7,0,4,11,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step325862 : Forces 13 101 13 [1,8,12,6,7,0,4,11,10,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step325863 : Forces 13 101 13 [1,8,0,6,7,12,4,11,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step325864 : Forces 13 101 13 [1,8,0,6,7,0,4,11,10,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231495 : Forces 13 101 12 [1,8,0,6,7,0,4,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step325861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325862⟩, True.intro⟩, True.intro⟩, step325863⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325865 : Forces 13 101 13 [1,8,0,6,7,0,4,0,10,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325866 : Forces 13 101 13 [1,8,12,6,7,0,4,0,10,11,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step325867 : Forces 13 101 13 [1,8,0,6,7,12,4,0,10,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325868 : Forces 13 101 13 [1,8,0,6,7,0,4,12,10,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231496 : Forces 13 101 12 [1,8,0,6,7,0,4,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step325865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325866⟩, True.intro⟩, True.intro⟩, step325867⟩, True.intro⟩, step325868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151534 : Forces 13 101 11 [1,8,0,6,7,0,4,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step231492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231493⟩, True.intro⟩, True.intro⟩, step231494⟩, True.intro⟩, step231495⟩, True.intro⟩, step231496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151535 : Forces 13 101 11 [1,8,0,6,7,0,4,0,0,10,3,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step88933 : Forces 13 101 10 [1,8,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step151530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151531⟩, True.intro⟩, True.intro⟩, step151532⟩, True.intro⟩, step151533⟩, step151534⟩, step151535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42845 : Forces 13 101 9 [1,8,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step88933
  decide +kernel

theorem step42846 : Forces 13 101 9 [1,0,8,6,7,0,4,0,0,0,3,2] [] Required := by
  refine priced 200 [(8,p 0x32cb2620e4c831441881cc3162882),(2,p 0x32caa4a0e448314398818c3162882),(13,p 0x19653250722398a18c4162882),(4,p 0x329a2420e1cc60e1882)] ?_
  decide +kernel

theorem step42847 : Forces 13 101 9 [1,0,0,6,7,8,4,0,0,0,3,2] [] Required := by
  refine priced 10001 [(255,p 0x32cb2620e290612828941079e3882),(63,p 0x32caa4a0e25061082884106962882),(733,p 0xcb299283884185922082),(414,p 0x65344841c38a1082),(605,p 0x55321080a1082)] ?_
  decide +kernel

theorem step88934 : Forces 13 101 10 [1,0,0,6,7,0,4,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step231497 : Forces 13 101 12 [1,9,0,6,7,0,4,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step427120 : Forces 13 101 15 [1,9,11,6,7,0,4,8,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427121 : Forces 13 101 15 [1,9,11,6,7,14,4,8,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step427122 : Forces 13 101 15 [1,9,11,6,7,0,4,8,14,0,3,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step427123 : Forces 13 101 15 [1,9,11,6,7,0,4,8,0,14,3,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step392173 : Forces 13 101 14 [1,9,11,6,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step427120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427121⟩, True.intro⟩, True.intro⟩, step427122⟩, step427123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325869 : Forces 13 101 13 [1,9,11,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step392173
  decide +kernel

theorem step231498 : Forces 13 101 12 [1,9,11,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325869
  decide +kernel

theorem step231499 : Forces 13 101 12 [1,9,0,6,7,11,4,8,0,0,3,2] [] Required := by
  refine priced 10001 [(526,p 0x65931281893894984a4a3c518828c2),(527,p 0x195494a04a4e2c418820c2),(526,p 0x6494a418c6)] ?_
  decide +kernel

theorem step231500 : Forces 13 101 12 [1,9,0,6,7,0,4,8,11,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step231501 : Forces 13 101 12 [1,9,0,6,7,0,4,8,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step151536 : Forces 13 101 11 [1,9,0,6,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step231497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231498⟩, True.intro⟩, True.intro⟩, step231499⟩, True.intro⟩, True.intro⟩, step231500⟩, step231501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88935 : Forces 13 101 10 [1,9,0,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151536
  decide +kernel

theorem step151537 : Forces 13 101 11 [1,0,9,6,7,0,4,8,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252726418a1cc4162882),(1,p 0xcb24a50252722398a18c4122082),(1,p 0x32992940f18c50e1882)] ?_
  decide +kernel

theorem step427124 : Forces 13 101 15 [1,10,9,6,7,0,4,8,0,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step427125 : Forces 13 101 15 [1,10,9,6,7,14,4,8,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step427126 : Forces 13 101 15 [1,10,9,6,7,0,4,8,14,0,3,2] [] Required := by
  refine collision 2 5 7 9 22 ?_
  decide +kernel

theorem step427127 : Forces 13 101 15 [1,10,9,6,7,0,4,8,0,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step392174 : Forces 13 101 14 [1,10,9,6,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step427124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427125⟩, True.intro⟩, True.intro⟩, step427126⟩, step427127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325870 : Forces 13 101 13 [1,10,9,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step392174
  decide +kernel

theorem step231502 : Forces 13 101 12 [1,10,9,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step325870
  decide +kernel

theorem step151538 : Forces 13 101 11 [1,10,9,6,7,0,4,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step231502
  decide +kernel

theorem step151539 : Forces 13 101 11 [1,0,9,6,7,10,4,8,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step151540 : Forces 13 101 11 [1,0,9,6,7,0,4,8,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 22 ?_
  decide +kernel

theorem step151541 : Forces 13 101 11 [1,0,9,6,7,0,4,8,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step88936 : Forces 13 101 10 [1,0,9,6,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step151537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151538⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151539⟩, True.intro⟩, True.intro⟩, step151540⟩, step151541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88937 : Forces 13 101 10 [1,0,0,6,7,9,4,8,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step88938 : Forces 13 101 10 [1,0,0,6,7,0,4,8,9,0,3,2] [] Required := by
  refine priced 10000 [(909,p 0x19314918a40b51c99062883106962882),(455,p 0x48a1082)] ?_
  decide +kernel

theorem step88939 : Forces 13 101 10 [1,0,0,6,7,0,4,8,0,9,3,2] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step42848 : Forces 13 101 9 [1,0,0,6,7,0,4,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step88934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88935⟩, step88936⟩, True.intro⟩, True.intro⟩, step88937⟩, True.intro⟩, True.intro⟩, step88938⟩, step88939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88940 : Forces 13 101 10 [1,0,0,6,7,0,4,0,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step231503 : Forces 13 101 12 [1,9,0,6,7,0,4,0,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step231504 : Forces 13 101 12 [1,9,11,6,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step325871 : Forces 13 101 13 [1,9,0,6,7,11,4,0,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step325872 : Forces 13 101 13 [1,9,12,6,7,11,4,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step325873 : Forces 13 101 13 [1,9,0,6,7,11,4,12,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step325874 : Forces 13 101 13 [1,9,0,6,7,11,4,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step231505 : Forces 13 101 12 [1,9,0,6,7,11,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step325871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325873⟩, True.intro⟩, step325874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325875 : Forces 13 101 13 [1,9,0,6,7,0,4,11,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step427128 : Forces 13 101 15 [1,9,12,6,7,0,4,11,8,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step427129 : Forces 13 101 15 [1,9,12,6,7,14,4,11,8,0,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step427130 : Forces 13 101 15 [1,9,12,6,7,0,4,11,8,14,3,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step392175 : Forces 13 101 14 [1,9,12,6,7,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step427128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step427130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325876 : Forces 13 101 13 [1,9,12,6,7,0,4,11,8,0,3,2] [] Required := by
  refine advance 3 5 ?_ step392175
  decide +kernel

theorem step325877 : Forces 13 101 13 [1,9,0,6,7,12,4,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step325878 : Forces 13 101 13 [1,9,0,6,7,0,4,11,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step231506 : Forces 13 101 12 [1,9,0,6,7,0,4,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step325875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325876⟩, True.intro⟩, True.intro⟩, step325877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step325878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step325879 : Forces 13 101 13 [1,9,0,6,7,0,4,0,8,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step325880 : Forces 13 101 13 [1,9,12,6,7,0,4,0,8,11,3,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step325881 : Forces 13 101 13 [1,9,0,6,7,12,4,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step325882 : Forces 13 101 13 [1,9,0,6,7,0,4,12,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step231507 : Forces 13 101 12 [1,9,0,6,7,0,4,0,8,11,3,2] [] Required := by
  refine splitGap ?_ step325879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step325880⟩, True.intro⟩, True.intro⟩, step325881⟩, True.intro⟩, step325882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151542 : Forces 13 101 11 [1,9,0,6,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step231503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step231504⟩, True.intro⟩, True.intro⟩, step231505⟩, True.intro⟩, step231506⟩, True.intro⟩, step231507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step88941 : Forces 13 101 10 [1,9,0,6,7,0,4,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step151542
  decide +kernel

theorem step88942 : Forces 13 101 10 [1,0,9,6,7,0,4,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314932520e4c8314398818c3162882),(1,p 0xc98a493250722398a18c4162882)] ?_
  decide +kernel

theorem step88943 : Forces 13 101 10 [1,0,0,6,7,9,4,0,8,0,3,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step88944 : Forces 13 101 10 [1,0,0,6,7,0,4,9,8,0,3,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step151543 : Forces 13 101 11 [1,0,0,6,7,0,4,0,8,9,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c99062873105962882),(1,p 0x4c941c88e62863104922082),(1,p 0x26420e3c631438e1882)] ?_
  decide +kernel

theorem step442560 : Forces 13 101 16 [1,10,0,6,7,0,4,0,8,9,3,2] [15] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step442561 : Forces 13 101 16 [1,10,15,6,7,0,4,0,8,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a0e3c73143188)] ?_
  decide +kernel

theorem step442562 : Forces 13 101 16 [1,10,0,6,7,15,4,0,8,9,3,2] [] Required := by
  refine collision 4 6 8 12 22 ?_
  decide +kernel

theorem step442563 : Forces 13 101 16 [1,10,0,6,7,0,4,15,8,9,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831441882c518828c2)] ?_
  decide +kernel

theorem step427131 : Forces 13 101 15 [1,10,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine splitGap ?_ step442560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442561⟩, True.intro⟩, True.intro⟩, step442562⟩, True.intro⟩, step442563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step392176 : Forces 13 101 14 [1,10,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine advance 9 12 ?_ step427131
  decide +kernel

theorem step325883 : Forces 13 101 13 [1,10,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine advance 3 5 ?_ step392176
  decide +kernel

theorem step231508 : Forces 13 101 12 [1,10,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine advance 9 11 ?_ step325883
  decide +kernel

theorem step151544 : Forces 13 101 11 [1,10,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine advance 0 2 ?_ step231508
  decide +kernel

theorem step151545 : Forces 13 101 11 [1,0,10,6,7,0,4,0,8,9,3,2] [] Required := by
  refine priced 18 [(1,p 0x19250726418a1cc4162882),(1,p 0x13250722398a18c4122082),(1,p 0x990838f18c50e1882)] ?_
  decide +kernel

theorem step151546 : Forces 13 101 11 [1,0,0,6,7,10,4,0,8,9,3,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step151547 : Forces 13 101 11 [1,0,0,6,7,0,4,10,8,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step88945 : Forces 13 101 10 [1,0,0,6,7,0,4,0,8,9,3,2] [] Required := by
  refine splitGap ?_ step151543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step151544⟩, step151545⟩, True.intro⟩, True.intro⟩, step151546⟩, True.intro⟩, step151547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42849 : Forces 13 101 9 [1,0,0,6,7,0,4,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step88940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step88941⟩, step88942⟩, True.intro⟩, True.intro⟩, step88943⟩, True.intro⟩, step88944⟩, True.intro⟩, step88945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42850 : Forces 13 101 9 [1,0,0,6,7,0,4,0,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step19256 : Forces 13 101 8 [1,0,0,6,7,0,4,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step42844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42845⟩, step42846⟩, True.intro⟩, True.intro⟩, step42847⟩, True.intro⟩, step42848⟩, step42849⟩, step42850⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101

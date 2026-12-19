import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34767 : Forces 13 101 9 [1,4,0,3,0,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34768 : Forces 13 101 9 [1,4,8,3,0,7,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step34769 : Forces 13 101 9 [1,4,0,3,8,7,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74212 : Forces 13 101 10 [1,4,0,3,0,7,8,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74213 : Forces 13 101 10 [1,4,9,3,0,7,8,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step74214 : Forces 13 101 10 [1,4,0,3,9,7,8,6,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step74215 : Forces 13 101 10 [1,4,0,3,0,7,8,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133905 : Forces 13 101 11 [1,4,0,3,0,7,8,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133906 : Forces 13 101 11 [1,4,10,3,0,7,8,6,0,9,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133907 : Forces 13 101 11 [1,4,0,3,10,7,8,6,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133908 : Forces 13 101 11 [1,4,0,3,0,7,8,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step133909 : Forces 13 101 11 [1,4,0,3,0,7,8,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74216 : Forces 13 101 10 [1,4,0,3,0,7,8,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step133905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133906⟩, True.intro⟩, step133907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133908⟩, True.intro⟩, step133909⟩, True.intro⟩
  decide +kernel

theorem step133910 : Forces 13 101 11 [1,4,0,3,0,7,8,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133911 : Forces 13 101 11 [1,4,10,3,0,7,8,6,0,0,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step133912 : Forces 13 101 11 [1,4,0,3,10,7,8,6,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step302180 : Forces 13 101 13 [1,4,0,3,0,7,8,6,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302181 : Forces 13 101 13 [1,4,12,3,0,7,8,6,10,0,9,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302182 : Forces 13 101 13 [1,4,0,3,12,7,8,6,10,0,9,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step302183 : Forces 13 101 13 [1,4,0,3,0,7,8,6,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step209905 : Forces 13 101 12 [1,4,0,3,0,7,8,6,10,0,9,2] [] Required := by
  refine splitGap ?_ step302180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302181⟩, True.intro⟩, step302182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133913 : Forces 13 101 11 [1,4,0,3,0,7,8,6,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209905
  decide +kernel

theorem step133914 : Forces 13 101 11 [1,4,0,3,0,7,8,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74217 : Forces 13 101 10 [1,4,0,3,0,7,8,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step133910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133911⟩, True.intro⟩, step133912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133913⟩, step133914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34770 : Forces 13 101 9 [1,4,0,3,0,7,8,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step74212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74213⟩, True.intro⟩, step74214⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74215⟩, step74216⟩, step74217⟩, True.intro⟩
  decide +kernel

theorem step74218 : Forces 13 101 10 [1,4,0,3,0,7,0,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74219 : Forces 13 101 10 [1,4,9,3,0,7,0,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step74220 : Forces 13 101 10 [1,4,0,3,9,7,0,6,8,0,0,2] [] Required := by
  refine priced 9998 [(167,p 0x32c98a48c520c94730939449c834618830c2),(666,p 0x32c98a48c520a92730939439c834618830c2),(1167,p 0x325294)] ?_
  decide +kernel

theorem step74221 : Forces 13 101 10 [1,4,0,3,0,7,9,6,8,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74222 : Forces 13 101 10 [1,4,0,3,0,7,0,6,8,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133915 : Forces 13 101 11 [1,4,0,3,0,7,0,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133916 : Forces 13 101 11 [1,4,10,3,0,7,0,6,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step133917 : Forces 13 101 11 [1,4,0,3,10,7,0,6,8,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730839441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step302184 : Forces 13 101 13 [1,4,0,3,0,7,10,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302185 : Forces 13 101 13 [1,4,12,3,0,7,10,6,8,0,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302186 : Forces 13 101 13 [1,4,0,3,12,7,10,6,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302187 : Forces 13 101 13 [1,4,0,3,0,7,10,6,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step209906 : Forces 13 101 12 [1,4,0,3,0,7,10,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step302184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302185⟩, True.intro⟩, step302186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133918 : Forces 13 101 11 [1,4,0,3,0,7,10,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209906
  decide +kernel

theorem step133919 : Forces 13 101 11 [1,4,0,3,0,7,0,6,8,10,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74223 : Forces 13 101 10 [1,4,0,3,0,7,0,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step133915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133916⟩, True.intro⟩, step133917⟩, True.intro⟩, step133918⟩, True.intro⟩, True.intro⟩, step133919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34771 : Forces 13 101 9 [1,4,0,3,0,7,0,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step74218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74219⟩, True.intro⟩, step74220⟩, True.intro⟩, step74221⟩, True.intro⟩, True.intro⟩, step74222⟩, step74223⟩, True.intro⟩
  decide +kernel

theorem step74224 : Forces 13 101 10 [1,4,0,3,0,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74225 : Forces 13 101 10 [1,4,9,3,0,7,0,6,0,8,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74226 : Forces 13 101 10 [1,4,0,3,9,7,0,6,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step133920 : Forces 13 101 11 [1,4,0,3,0,7,9,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133921 : Forces 13 101 11 [1,4,10,3,0,7,9,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133922 : Forces 13 101 11 [1,4,0,3,10,7,9,6,0,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133923 : Forces 13 101 11 [1,4,0,3,0,7,9,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step209907 : Forces 13 101 12 [1,4,0,3,0,7,9,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209908 : Forces 13 101 12 [1,4,11,3,0,7,9,6,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209909 : Forces 13 101 12 [1,4,0,3,11,7,9,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step209910 : Forces 13 101 12 [1,4,0,3,0,7,9,6,11,8,10,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step133924 : Forces 13 101 11 [1,4,0,3,0,7,9,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step209907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209908⟩, True.intro⟩, step209909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74227 : Forces 13 101 10 [1,4,0,3,0,7,9,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step133920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133921⟩, True.intro⟩, step133922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133923⟩, True.intro⟩, step133924⟩, True.intro⟩
  decide +kernel

theorem step74228 : Forces 13 101 10 [1,4,0,3,0,7,0,6,9,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133925 : Forces 13 101 11 [1,4,0,3,0,7,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133926 : Forces 13 101 11 [1,4,10,3,0,7,0,6,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133927 : Forces 13 101 11 [1,4,0,3,10,7,0,6,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step133928 : Forces 13 101 11 [1,4,0,3,0,7,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step302188 : Forces 13 101 13 [1,4,0,3,0,7,0,6,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302189 : Forces 13 101 13 [1,4,12,3,0,7,0,6,10,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302190 : Forces 13 101 13 [1,4,0,3,12,7,0,6,10,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step302191 : Forces 13 101 13 [1,4,0,3,0,7,12,6,10,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step209911 : Forces 13 101 12 [1,4,0,3,0,7,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step302188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302189⟩, True.intro⟩, step302190⟩, True.intro⟩, step302191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133929 : Forces 13 101 11 [1,4,0,3,0,7,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step209911
  decide +kernel

theorem step74229 : Forces 13 101 10 [1,4,0,3,0,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step133925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133926⟩, True.intro⟩, step133927⟩, True.intro⟩, step133928⟩, True.intro⟩, step133929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34772 : Forces 13 101 9 [1,4,0,3,0,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step74224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74225⟩, True.intro⟩, step74226⟩, True.intro⟩, step74227⟩, True.intro⟩, step74228⟩, True.intro⟩, step74229⟩, True.intro⟩
  decide +kernel

theorem step74230 : Forces 13 101 10 [1,4,0,3,0,7,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74231 : Forces 13 101 10 [1,4,9,3,0,7,0,6,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74232 : Forces 13 101 10 [1,4,0,3,9,7,0,6,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step209912 : Forces 13 101 12 [1,4,0,3,0,7,9,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209913 : Forces 13 101 12 [1,4,11,3,0,7,9,6,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step209914 : Forces 13 101 12 [1,4,0,3,11,7,9,6,0,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0x65931281493894984a4a34618830c2),(294,p 0x32c98940a49c4a4c34618830c2),(294,p 0x32c98940a49c4a4c34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step302192 : Forces 13 101 13 [1,4,0,3,0,7,9,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302193 : Forces 13 101 13 [1,4,12,3,0,7,9,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302194 : Forces 13 101 13 [1,4,0,3,12,7,9,6,11,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step302195 : Forces 13 101 13 [1,4,0,3,0,7,9,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209915 : Forces 13 101 12 [1,4,0,3,0,7,9,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step302192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302193⟩, True.intro⟩, step302194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302196 : Forces 13 101 13 [1,4,0,3,0,7,9,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302197 : Forces 13 101 13 [1,4,12,3,0,7,9,6,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302198 : Forces 13 101 13 [1,4,0,3,12,7,9,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step376542 : Forces 13 101 14 [1,4,0,3,0,7,9,6,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376543 : Forces 13 101 14 [1,4,13,3,0,7,9,6,12,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376544 : Forces 13 101 14 [1,4,0,3,13,7,9,6,12,11,8,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step302199 : Forces 13 101 13 [1,4,0,3,0,7,9,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step376542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376543⟩, True.intro⟩, step376544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209916 : Forces 13 101 12 [1,4,0,3,0,7,9,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step302196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302197⟩, True.intro⟩, step302198⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302199⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133930 : Forces 13 101 11 [1,4,0,3,0,7,9,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step209912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209913⟩, True.intro⟩, step209914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209915⟩, step209916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74233 : Forces 13 101 10 [1,4,0,3,0,7,9,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133930
  decide +kernel

theorem step209917 : Forces 13 101 12 [1,4,0,3,0,7,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209918 : Forces 13 101 12 [1,4,11,3,0,7,0,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step209919 : Forces 13 101 12 [1,4,0,3,11,7,0,6,9,0,8,2] [] Required := by
  refine priced 33 [(2,p 0xc98a48c520a92730839441c834618830c2),(1,p 0xc98a48c520a92730839441c82c518828c2),(3,p 0x5294)] ?_
  decide +kernel

theorem step302200 : Forces 13 101 13 [1,4,0,3,0,7,11,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302201 : Forces 13 101 13 [1,4,12,3,0,7,11,6,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302202 : Forces 13 101 13 [1,4,0,3,12,7,11,6,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step302203 : Forces 13 101 13 [1,4,0,3,0,7,11,6,9,12,8,2] [] Required := by
  refine priced 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step209920 : Forces 13 101 12 [1,4,0,3,0,7,11,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step302200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302201⟩, True.intro⟩, step302202⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302204 : Forces 13 101 13 [1,4,0,3,0,7,0,6,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302205 : Forces 13 101 13 [1,4,12,3,0,7,0,6,9,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302206 : Forces 13 101 13 [1,4,0,3,12,7,0,6,9,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step302207 : Forces 13 101 13 [1,4,0,3,0,7,12,6,9,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step209921 : Forces 13 101 12 [1,4,0,3,0,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step302204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302205⟩, True.intro⟩, step302206⟩, True.intro⟩, step302207⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133931 : Forces 13 101 11 [1,4,0,3,0,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step209917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209918⟩, True.intro⟩, step209919⟩, True.intro⟩, step209920⟩, True.intro⟩, True.intro⟩, step209921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74234 : Forces 13 101 10 [1,4,0,3,0,7,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133931
  decide +kernel

theorem step209922 : Forces 13 101 12 [1,4,0,3,0,7,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209923 : Forces 13 101 12 [1,4,11,3,0,7,0,6,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302208 : Forces 13 101 13 [1,4,0,3,11,7,0,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302209 : Forces 13 101 13 [1,4,12,3,11,7,0,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302210 : Forces 13 101 13 [1,4,0,3,11,7,12,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step302211 : Forces 13 101 13 [1,4,0,3,11,7,0,6,12,9,8,2] [] Required := by
  refine collision 3 6 8 10 21 ?_
  decide +kernel

theorem step209924 : Forces 13 101 12 [1,4,0,3,11,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step302208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302210⟩, True.intro⟩, step302211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209925 : Forces 13 101 12 [1,4,0,3,0,7,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step209926 : Forces 13 101 12 [1,4,0,3,0,7,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step133932 : Forces 13 101 11 [1,4,0,3,0,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step209922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209923⟩, True.intro⟩, step209924⟩, True.intro⟩, step209925⟩, True.intro⟩, step209926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74235 : Forces 13 101 10 [1,4,0,3,0,7,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133932
  decide +kernel

theorem step34773 : Forces 13 101 9 [1,4,0,3,0,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step74230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74231⟩, True.intro⟩, step74232⟩, True.intro⟩, step74233⟩, True.intro⟩, step74234⟩, step74235⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15487 : Forces 13 101 8 [1,4,0,3,0,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step34767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34768⟩, True.intro⟩, step34769⟩, True.intro⟩, step34770⟩, True.intro⟩, step34771⟩, step34772⟩, step34773⟩, True.intro⟩
  decide +kernel

theorem step34774 : Forces 13 101 9 [1,4,0,3,0,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step34775 : Forces 13 101 9 [1,4,8,3,0,0,7,6,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step34776 : Forces 13 101 9 [1,4,0,3,8,0,7,6,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x65964c4a0524e44831441882c518828c2),(555,p 0x65964a4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step74236 : Forces 13 101 10 [1,4,0,3,0,8,7,6,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74237 : Forces 13 101 10 [1,4,9,3,0,8,7,6,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step74238 : Forces 13 101 10 [1,4,0,3,9,8,7,6,0,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x19659312814938a4984a4a3c618830c2)] ?_
  decide +kernel

theorem step74239 : Forces 13 101 10 [1,4,0,3,0,8,7,6,9,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133933 : Forces 13 101 11 [1,4,0,3,0,8,7,6,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133934 : Forces 13 101 11 [1,4,10,3,0,8,7,6,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133935 : Forces 13 101 11 [1,4,0,3,10,8,7,6,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step133936 : Forces 13 101 11 [1,4,0,3,0,8,7,6,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step133937 : Forces 13 101 11 [1,4,0,3,0,8,7,6,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74240 : Forces 13 101 10 [1,4,0,3,0,8,7,6,0,9,0,2] [] Required := by
  refine splitGap ?_ step133933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133934⟩, True.intro⟩, step133935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133936⟩, True.intro⟩, step133937⟩, True.intro⟩
  decide +kernel

theorem step133938 : Forces 13 101 11 [1,4,0,3,0,8,7,6,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133939 : Forces 13 101 11 [1,4,10,3,0,8,7,6,0,0,9,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133940 : Forces 13 101 11 [1,4,0,3,10,8,7,6,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step302212 : Forces 13 101 13 [1,4,0,3,0,8,7,6,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302213 : Forces 13 101 13 [1,4,12,3,0,8,7,6,10,0,9,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302214 : Forces 13 101 13 [1,4,0,3,12,8,7,6,10,0,9,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step302215 : Forces 13 101 13 [1,4,0,3,0,8,7,6,10,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step209927 : Forces 13 101 12 [1,4,0,3,0,8,7,6,10,0,9,2] [] Required := by
  refine splitGap ?_ step302212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302213⟩, True.intro⟩, step302214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133941 : Forces 13 101 11 [1,4,0,3,0,8,7,6,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209927
  decide +kernel

theorem step133942 : Forces 13 101 11 [1,4,0,3,0,8,7,6,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74241 : Forces 13 101 10 [1,4,0,3,0,8,7,6,0,0,9,2] [] Required := by
  refine splitGap ?_ step133938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133939⟩, True.intro⟩, step133940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133941⟩, step133942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34777 : Forces 13 101 9 [1,4,0,3,0,8,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step74236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74237⟩, True.intro⟩, step74238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74239⟩, step74240⟩, step74241⟩, True.intro⟩
  decide +kernel

theorem step74242 : Forces 13 101 10 [1,4,0,3,0,0,7,6,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step74243 : Forces 13 101 10 [1,4,9,3,0,0,7,6,8,0,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step74244 : Forces 13 101 10 [1,4,0,3,9,0,7,6,8,0,0,2] [] Required := by
  refine priced 10006 [(127,p 0x32c98a48c520628e549314498844718838c2),(632,p 0x32c98a48c520528e4c831439882c518828c2),(254,p 0x32c98a48a520528e4c731431882c518828c2)] ?_
  decide +kernel

theorem step74245 : Forces 13 101 10 [1,4,0,3,0,9,7,6,8,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74246 : Forces 13 101 10 [1,4,0,3,0,0,7,6,8,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step133943 : Forces 13 101 11 [1,4,0,3,0,0,7,6,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step133944 : Forces 13 101 11 [1,4,10,3,0,0,7,6,8,0,9,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step133945 : Forces 13 101 11 [1,4,0,3,10,0,7,6,8,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step302216 : Forces 13 101 13 [1,4,0,3,0,10,7,6,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302217 : Forces 13 101 13 [1,4,12,3,0,10,7,6,8,0,9,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step302218 : Forces 13 101 13 [1,4,0,3,12,10,7,6,8,0,9,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302219 : Forces 13 101 13 [1,4,0,3,0,10,7,6,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step209928 : Forces 13 101 12 [1,4,0,3,0,10,7,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step302216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302217⟩, True.intro⟩, step302218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302219⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133946 : Forces 13 101 11 [1,4,0,3,0,10,7,6,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209928
  decide +kernel

theorem step133947 : Forces 13 101 11 [1,4,0,3,0,0,7,6,8,10,9,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step74247 : Forces 13 101 10 [1,4,0,3,0,0,7,6,8,0,9,2] [] Required := by
  refine splitGap ?_ step133943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133944⟩, True.intro⟩, step133945⟩, step133946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34778 : Forces 13 101 9 [1,4,0,3,0,0,7,6,8,0,0,2] [] Required := by
  refine splitGap ?_ step74242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74243⟩, True.intro⟩, step74244⟩, step74245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74246⟩, step74247⟩, True.intro⟩
  decide +kernel

theorem step74248 : Forces 13 101 10 [1,4,0,3,0,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74249 : Forces 13 101 10 [1,4,9,3,0,0,7,6,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step74250 : Forces 13 101 10 [1,4,0,3,9,0,7,6,0,8,0,2] [] Required := by
  refine priced 84 [(3,p 0x3262d464c4a0524e4c8314418834518828c2),(1,p 0x3262d464c4a0524e4c831441882c518828c2),(3,p 0x3262d464a4a0524e44831441882c518828c2),(2,p 0x3262d464a4a0524e44731439882c518828c2)] ?_
  decide +kernel

theorem step133948 : Forces 13 101 11 [1,4,0,3,0,9,7,6,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133949 : Forces 13 101 11 [1,4,10,3,0,9,7,6,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step133950 : Forces 13 101 11 [1,4,0,3,10,9,7,6,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step133951 : Forces 13 101 11 [1,4,0,3,0,9,7,6,10,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step209929 : Forces 13 101 12 [1,4,0,3,0,9,7,6,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209930 : Forces 13 101 12 [1,4,11,3,0,9,7,6,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209931 : Forces 13 101 12 [1,4,0,3,11,9,7,6,0,8,10,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step209932 : Forces 13 101 12 [1,4,0,3,0,9,7,6,11,8,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step133952 : Forces 13 101 11 [1,4,0,3,0,9,7,6,0,8,10,2] [] Required := by
  refine splitGap ?_ step209929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209930⟩, True.intro⟩, step209931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74251 : Forces 13 101 10 [1,4,0,3,0,9,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step133948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133949⟩, True.intro⟩, step133950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133951⟩, True.intro⟩, step133952⟩, True.intro⟩
  decide +kernel

theorem step74252 : Forces 13 101 10 [1,4,0,3,0,0,7,6,9,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x19316a18b48c5a09a239482c518828c2),(666,p 0xc98b50c5a489e314824418820c2)] ?_
  decide +kernel

theorem step133953 : Forces 13 101 11 [1,4,0,3,0,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step133954 : Forces 13 101 11 [1,4,10,3,0,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133955 : Forces 13 101 11 [1,4,0,3,10,0,7,6,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step133956 : Forces 13 101 11 [1,4,0,3,0,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step133957 : Forces 13 101 11 [1,4,0,3,0,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step74253 : Forces 13 101 10 [1,4,0,3,0,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step133953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133954⟩, True.intro⟩, step133955⟩, step133956⟩, True.intro⟩, True.intro⟩, step133957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34779 : Forces 13 101 9 [1,4,0,3,0,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step74248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74249⟩, True.intro⟩, step74250⟩, step74251⟩, True.intro⟩, True.intro⟩, step74252⟩, True.intro⟩, step74253⟩, True.intro⟩
  decide +kernel

theorem step74254 : Forces 13 101 10 [1,4,0,3,0,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74255 : Forces 13 101 10 [1,4,9,3,0,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step209933 : Forces 13 101 12 [1,4,0,3,9,0,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step209934 : Forces 13 101 12 [1,4,11,3,9,0,7,6,0,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step209935 : Forces 13 101 12 [1,4,0,3,9,11,7,6,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step209936 : Forces 13 101 12 [1,4,0,3,9,0,7,6,11,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520528e4c831441882c518828c2),(278,p 0x64b524529044731431882c518828c2)] ?_
  decide +kernel

theorem step417946 : Forces 13 101 15 [1,4,0,3,9,0,7,6,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step417947 : Forces 13 101 15 [1,4,14,3,9,0,7,6,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step417948 : Forces 13 101 15 [1,4,0,3,9,14,7,6,0,11,8,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step417949 : Forces 13 101 15 [1,4,0,3,9,0,7,6,14,11,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step376545 : Forces 13 101 14 [1,4,0,3,9,0,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step417946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417947⟩, True.intro⟩, True.intro⟩, step417948⟩, True.intro⟩, True.intro⟩, step417949⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302220 : Forces 13 101 13 [1,4,0,3,9,0,7,6,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step376545
  decide +kernel

theorem step209937 : Forces 13 101 12 [1,4,0,3,9,0,7,6,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step302220
  decide +kernel

theorem step133958 : Forces 13 101 11 [1,4,0,3,9,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step209933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209934⟩, True.intro⟩, True.intro⟩, step209935⟩, True.intro⟩, True.intro⟩, step209936⟩, step209937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74256 : Forces 13 101 10 [1,4,0,3,9,0,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133958
  decide +kernel

theorem step209938 : Forces 13 101 12 [1,4,0,3,0,9,7,6,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209939 : Forces 13 101 12 [1,4,11,3,0,9,7,6,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step209940 : Forces 13 101 12 [1,4,0,3,11,9,7,6,0,0,8,2] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x32c94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step302221 : Forces 13 101 13 [1,4,0,3,0,9,7,6,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302222 : Forces 13 101 13 [1,4,12,3,0,9,7,6,11,0,8,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302223 : Forces 13 101 13 [1,4,0,3,12,9,7,6,11,0,8,2] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step302224 : Forces 13 101 13 [1,4,0,3,0,9,7,6,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209941 : Forces 13 101 12 [1,4,0,3,0,9,7,6,11,0,8,2] [] Required := by
  refine splitGap ?_ step302221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302222⟩, True.intro⟩, step302223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302225 : Forces 13 101 13 [1,4,0,3,0,9,7,6,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302226 : Forces 13 101 13 [1,4,12,3,0,9,7,6,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step302227 : Forces 13 101 13 [1,4,0,3,12,9,7,6,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step417950 : Forces 13 101 15 [1,4,0,3,0,9,7,6,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417951 : Forces 13 101 15 [1,4,14,3,0,9,7,6,12,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step417952 : Forces 13 101 15 [1,4,0,3,14,9,7,6,12,11,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step376546 : Forces 13 101 14 [1,4,0,3,0,9,7,6,12,11,8,2] [] Required := by
  refine splitGap ?_ step417950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417951⟩, True.intro⟩, step417952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302228 : Forces 13 101 13 [1,4,0,3,0,9,7,6,12,11,8,2] [] Required := by
  refine advance 6 8 ?_ step376546
  decide +kernel

theorem step209942 : Forces 13 101 12 [1,4,0,3,0,9,7,6,0,11,8,2] [] Required := by
  refine splitGap ?_ step302225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302226⟩, True.intro⟩, step302227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302228⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133959 : Forces 13 101 11 [1,4,0,3,0,9,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step209938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209939⟩, True.intro⟩, step209940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209941⟩, step209942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74257 : Forces 13 101 10 [1,4,0,3,0,9,7,6,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133959
  decide +kernel

theorem step209943 : Forces 13 101 12 [1,4,0,3,0,0,7,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step209944 : Forces 13 101 12 [1,4,11,3,0,0,7,6,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step209945 : Forces 13 101 12 [1,4,0,3,11,0,7,6,9,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520528e4c831441882c518828c2),(278,p 0x64b524529044731431882c518828c2)] ?_
  decide +kernel

theorem step302229 : Forces 13 101 13 [1,4,0,3,0,11,7,6,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302230 : Forces 13 101 13 [1,4,12,3,0,11,7,6,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step302231 : Forces 13 101 13 [1,4,0,3,12,11,7,6,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step302232 : Forces 13 101 13 [1,4,0,3,0,11,7,6,9,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step209946 : Forces 13 101 12 [1,4,0,3,0,11,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step302229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302230⟩, True.intro⟩, step302231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209947 : Forces 13 101 12 [1,4,0,3,0,0,7,6,9,11,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step133960 : Forces 13 101 11 [1,4,0,3,0,0,7,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step209943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209944⟩, True.intro⟩, step209945⟩, step209946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209947⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74258 : Forces 13 101 10 [1,4,0,3,0,0,7,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133960
  decide +kernel

theorem step209948 : Forces 13 101 12 [1,4,0,3,0,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step209949 : Forces 13 101 12 [1,4,11,3,0,0,7,6,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step302233 : Forces 13 101 13 [1,4,0,3,11,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302234 : Forces 13 101 13 [1,4,12,3,11,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step302235 : Forces 13 101 13 [1,4,0,3,11,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step302236 : Forces 13 101 13 [1,4,0,3,11,0,7,6,12,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step209950 : Forces 13 101 12 [1,4,0,3,11,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step302233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302234⟩, True.intro⟩, True.intro⟩, step302235⟩, True.intro⟩, True.intro⟩, step302236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302237 : Forces 13 101 13 [1,4,0,3,0,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302238 : Forces 13 101 13 [1,4,12,3,0,11,7,6,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step417953 : Forces 13 101 15 [1,4,0,3,12,11,7,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417954 : Forces 13 101 15 [1,4,14,3,12,11,7,6,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417955 : Forces 13 101 15 [1,4,0,3,12,11,7,6,14,9,8,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step376547 : Forces 13 101 14 [1,4,0,3,12,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step417953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417955⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302239 : Forces 13 101 13 [1,4,0,3,12,11,7,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step376547
  decide +kernel

theorem step302240 : Forces 13 101 13 [1,4,0,3,0,11,7,6,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step209951 : Forces 13 101 12 [1,4,0,3,0,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step302237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302238⟩, True.intro⟩, step302239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209952 : Forces 13 101 12 [1,4,0,3,0,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step133961 : Forces 13 101 11 [1,4,0,3,0,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step209948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209949⟩, True.intro⟩, step209950⟩, step209951⟩, True.intro⟩, True.intro⟩, step209952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74259 : Forces 13 101 10 [1,4,0,3,0,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133961
  decide +kernel

theorem step34780 : Forces 13 101 9 [1,4,0,3,0,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step74254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74255⟩, True.intro⟩, step74256⟩, step74257⟩, True.intro⟩, True.intro⟩, step74258⟩, step74259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15488 : Forces 13 101 8 [1,4,0,3,0,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step34774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34775⟩, True.intro⟩, step34776⟩, step34777⟩, True.intro⟩, True.intro⟩, step34778⟩, step34779⟩, step34780⟩, True.intro⟩
  decide +kernel

end Pure13L101

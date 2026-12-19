import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46437 : Forces 13 101 9 [3,1,0,6,0,0,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step46438 : Forces 13 101 9 [3,1,8,6,0,0,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step46439 : Forces 13 101 9 [3,1,0,6,8,0,5,7,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step95274 : Forces 13 101 10 [3,1,0,6,0,8,5,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step95275 : Forces 13 101 10 [3,1,9,6,0,8,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step95276 : Forces 13 101 10 [3,1,0,6,9,8,5,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step95277 : Forces 13 101 10 [3,1,0,6,0,8,5,7,9,0,0,2] [] Required := by
  refine priced 9996 [(103,p 0x32c98a48c520628e31462a494844818838c2),(35,p 0x32c98a48c520628e2d4626494844818838c2),(103,p 0x32c98a48c520628e2d4626494834618830c2),(1069,p 0x65931491e314824418820c2)] ?_
  decide +kernel

theorem step159769 : Forces 13 101 11 [3,1,0,6,0,8,5,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159770 : Forces 13 101 11 [3,1,10,6,0,8,5,7,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step159771 : Forces 13 101 11 [3,1,0,6,10,8,5,7,0,9,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159772 : Forces 13 101 11 [3,1,0,6,0,8,5,7,10,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159773 : Forces 13 101 11 [3,1,0,6,0,8,5,7,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95278 : Forces 13 101 10 [3,1,0,6,0,8,5,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step159769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159770⟩, True.intro⟩, step159771⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159772⟩, True.intro⟩, step159773⟩, True.intro⟩
  decide +kernel

theorem step159774 : Forces 13 101 11 [3,1,0,6,0,8,5,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step159775 : Forces 13 101 11 [3,1,10,6,0,8,5,7,0,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159776 : Forces 13 101 11 [3,1,0,6,10,8,5,7,0,0,9,2] [] Required := by
  refine priced 9999 [(159,p 0xcb26250312718930a4944a4844818840c2),(317,p 0x659312818938a4984a4a34618830c2),(1111,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step159777 : Forces 13 101 11 [3,1,0,6,0,8,5,7,10,0,9,2] [] Required := by
  refine priced 10004 [(263,p 0xc98a48c520628e294626414834618830c2),(176,p 0x64c5246290294722394824418820c2),(965,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step430247 : Forces 13 101 15 [3,1,0,6,0,8,5,7,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step430248 : Forces 13 101 15 [3,1,14,6,0,8,5,7,0,10,9,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step430249 : Forces 13 101 15 [3,1,0,6,14,8,5,7,0,10,9,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step430250 : Forces 13 101 15 [3,1,0,6,0,8,5,7,14,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step399054 : Forces 13 101 14 [3,1,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine splitGap ?_ step430247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430248⟩, True.intro⟩, step430249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339898 : Forces 13 101 13 [3,1,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step399054
  decide +kernel

theorem step244040 : Forces 13 101 12 [3,1,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step339898
  decide +kernel

theorem step159778 : Forces 13 101 11 [3,1,0,6,0,8,5,7,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step244040
  decide +kernel

theorem step95279 : Forces 13 101 10 [3,1,0,6,0,8,5,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step159774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159775⟩, True.intro⟩, step159776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159777⟩, step159778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46440 : Forces 13 101 9 [3,1,0,6,0,8,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step95274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95275⟩, True.intro⟩, step95276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95277⟩, step95278⟩, step95279⟩, True.intro⟩
  decide +kernel

theorem step46441 : Forces 13 101 9 [3,1,0,6,0,0,5,7,8,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step95280 : Forces 13 101 10 [3,1,0,6,0,0,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95281 : Forces 13 101 10 [3,1,9,6,0,0,5,7,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step95282 : Forces 13 101 10 [3,1,0,6,9,0,5,7,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step159779 : Forces 13 101 11 [3,1,0,6,0,9,5,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159780 : Forces 13 101 11 [3,1,10,6,0,9,5,7,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step159781 : Forces 13 101 11 [3,1,0,6,10,9,5,7,0,8,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159782 : Forces 13 101 11 [3,1,0,6,0,9,5,7,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159783 : Forces 13 101 11 [3,1,0,6,0,9,5,7,0,8,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step95283 : Forces 13 101 10 [3,1,0,6,0,9,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step159779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159780⟩, True.intro⟩, step159781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159782⟩, True.intro⟩, step159783⟩, True.intro⟩
  decide +kernel

theorem step95284 : Forces 13 101 10 [3,1,0,6,0,0,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step159784 : Forces 13 101 11 [3,1,0,6,0,0,5,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step159785 : Forces 13 101 11 [3,1,10,6,0,0,5,7,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399055 : Forces 13 101 14 [3,1,0,6,10,0,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399056 : Forces 13 101 14 [3,1,13,6,10,0,5,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step430251 : Forces 13 101 15 [3,1,0,6,10,13,5,7,0,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step430252 : Forces 13 101 15 [3,1,14,6,10,13,5,7,0,8,9,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step430253 : Forces 13 101 15 [3,1,0,6,10,13,5,7,14,8,9,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step399057 : Forces 13 101 14 [3,1,0,6,10,13,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step430251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430252⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step399058 : Forces 13 101 14 [3,1,0,6,10,0,5,7,13,8,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step339899 : Forces 13 101 13 [3,1,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step399055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399056⟩, True.intro⟩, True.intro⟩, step399057⟩, True.intro⟩, True.intro⟩, step399058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244041 : Forces 13 101 12 [3,1,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step339899
  decide +kernel

theorem step159786 : Forces 13 101 11 [3,1,0,6,10,0,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244041
  decide +kernel

theorem step399059 : Forces 13 101 14 [3,1,0,6,0,10,5,7,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399060 : Forces 13 101 14 [3,1,13,6,0,10,5,7,0,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399061 : Forces 13 101 14 [3,1,0,6,13,10,5,7,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399062 : Forces 13 101 14 [3,1,0,6,0,10,5,7,13,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step339900 : Forces 13 101 13 [3,1,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step399059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399060⟩, True.intro⟩, step399061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244042 : Forces 13 101 12 [3,1,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step339900
  decide +kernel

theorem step159787 : Forces 13 101 11 [3,1,0,6,0,10,5,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step244042
  decide +kernel

theorem step159788 : Forces 13 101 11 [3,1,0,6,0,0,5,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step95285 : Forces 13 101 10 [3,1,0,6,0,0,5,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step159784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159785⟩, True.intro⟩, step159786⟩, step159787⟩, True.intro⟩, True.intro⟩, step159788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46442 : Forces 13 101 9 [3,1,0,6,0,0,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step95280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95281⟩, True.intro⟩, step95282⟩, step95283⟩, True.intro⟩, True.intro⟩, step95284⟩, True.intro⟩, step95285⟩, True.intro⟩
  decide +kernel

theorem step95286 : Forces 13 101 10 [3,1,0,6,0,0,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step95287 : Forces 13 101 10 [3,1,9,6,0,0,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95288 : Forces 13 101 10 [3,1,0,6,9,0,5,7,0,0,8,2] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964a4a0524e44831441882c518828c2),(222,p 0x1964a4a0524e44831439882c518828c2),(222,p 0x1964a4a04a4e44831439882c518828c2),(445,p 0x5294)] ?_
  decide +kernel

theorem step244043 : Forces 13 101 12 [3,1,0,6,0,9,5,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step244044 : Forces 13 101 12 [3,1,11,6,0,9,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step244045 : Forces 13 101 12 [3,1,0,6,11,9,5,7,0,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step399063 : Forces 13 101 14 [3,1,0,6,0,9,5,7,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step399064 : Forces 13 101 14 [3,1,13,6,0,9,5,7,11,0,8,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step399065 : Forces 13 101 14 [3,1,0,6,13,9,5,7,11,0,8,2] [] Required := by
  refine priced 10005 [(233,p 0x19314918a40c51c628c3c718838c2),(232,p 0x19314918a40c51c5a8c3c718838c2),(233,p 0x19314918a40c51c5a8c3c618830c2)] ?_
  decide +kernel

theorem step399066 : Forces 13 101 14 [3,1,0,6,0,9,5,7,11,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step339901 : Forces 13 101 13 [3,1,0,6,0,9,5,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step399063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399064⟩, True.intro⟩, step399065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244046 : Forces 13 101 12 [3,1,0,6,0,9,5,7,11,0,8,2] [] Required := by
  refine advance 6 8 ?_ step339901
  decide +kernel

theorem step244047 : Forces 13 101 12 [3,1,0,6,0,9,5,7,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step159789 : Forces 13 101 11 [3,1,0,6,0,9,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step244043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244044⟩, True.intro⟩, step244045⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244046⟩, step244047⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95289 : Forces 13 101 10 [3,1,0,6,0,9,5,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159789
  decide +kernel

theorem step244048 : Forces 13 101 12 [3,1,0,6,0,0,5,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244049 : Forces 13 101 12 [3,1,11,6,0,0,5,7,9,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step244050 : Forces 13 101 12 [3,1,0,6,11,0,5,7,9,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step244051 : Forces 13 101 12 [3,1,0,6,0,11,5,7,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244052 : Forces 13 101 12 [3,1,0,6,0,0,5,7,9,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step159790 : Forces 13 101 11 [3,1,0,6,0,0,5,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step244048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244049⟩, True.intro⟩, step244050⟩, step244051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95290 : Forces 13 101 10 [3,1,0,6,0,0,5,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159790
  decide +kernel

theorem step244053 : Forces 13 101 12 [3,1,0,6,0,0,5,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step244054 : Forces 13 101 12 [3,1,11,6,0,0,5,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step244055 : Forces 13 101 12 [3,1,0,6,11,0,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step399067 : Forces 13 101 14 [3,1,0,6,0,11,5,7,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step399068 : Forces 13 101 14 [3,1,13,6,0,11,5,7,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step399069 : Forces 13 101 14 [3,1,0,6,13,11,5,7,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step399070 : Forces 13 101 14 [3,1,0,6,0,11,5,7,13,9,8,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step339902 : Forces 13 101 13 [3,1,0,6,0,11,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step399067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399068⟩, True.intro⟩, step399069⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244056 : Forces 13 101 12 [3,1,0,6,0,11,5,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step339902
  decide +kernel

theorem step244057 : Forces 13 101 12 [3,1,0,6,0,0,5,7,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step159791 : Forces 13 101 11 [3,1,0,6,0,0,5,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step244053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244054⟩, True.intro⟩, step244055⟩, step244056⟩, True.intro⟩, True.intro⟩, step244057⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95291 : Forces 13 101 10 [3,1,0,6,0,0,5,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159791
  decide +kernel

theorem step46443 : Forces 13 101 9 [3,1,0,6,0,0,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step95286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95287⟩, True.intro⟩, step95288⟩, step95289⟩, True.intro⟩, True.intro⟩, step95290⟩, step95291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20351 : Forces 13 101 8 [3,1,0,6,0,0,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46438⟩, True.intro⟩, step46439⟩, step46440⟩, True.intro⟩, True.intro⟩, step46441⟩, step46442⟩, step46443⟩, True.intro⟩
  decide +kernel

theorem step46444 : Forces 13 101 9 [3,1,0,6,0,0,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step46445 : Forces 13 101 9 [3,1,8,6,0,0,5,0,7,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step46446 : Forces 13 101 9 [3,1,0,6,8,0,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step46447 : Forces 13 101 9 [3,1,0,6,0,8,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step46448 : Forces 13 101 9 [3,1,0,6,0,0,5,8,7,0,0,2] [] Required := by
  refine priced 10000 [(758,p 0x659314918a40a51c9a239482c518828c2),(151,p 0x659314914a40a51c9a239482c518828c2),(303,p 0x1964a52489a294824418820c2),(606,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46449 : Forces 13 101 9 [3,1,0,6,0,0,5,0,7,8,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step95292 : Forces 13 101 10 [3,1,0,6,0,0,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step95293 : Forces 13 101 10 [3,1,9,6,0,0,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step244058 : Forces 13 101 12 [3,1,0,6,9,0,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step244059 : Forces 13 101 12 [3,1,11,6,9,0,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step339903 : Forces 13 101 13 [3,1,0,6,9,11,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339904 : Forces 13 101 13 [3,1,12,6,9,11,5,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step339905 : Forces 13 101 13 [3,1,0,6,9,11,5,12,7,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c528c34618830c2),(416,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step339906 : Forces 13 101 13 [3,1,0,6,9,11,5,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step244060 : Forces 13 101 12 [3,1,0,6,9,11,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step339903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339905⟩, True.intro⟩, step339906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244061 : Forces 13 101 12 [3,1,0,6,9,0,5,11,7,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step339907 : Forces 13 101 13 [3,1,0,6,9,0,5,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step339908 : Forces 13 101 13 [3,1,12,6,9,0,5,0,7,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step339909 : Forces 13 101 13 [3,1,0,6,9,12,5,0,7,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step339910 : Forces 13 101 13 [3,1,0,6,9,0,5,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step244062 : Forces 13 101 12 [3,1,0,6,9,0,5,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step339907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339908⟩, True.intro⟩, True.intro⟩, step339909⟩, True.intro⟩, step339910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159792 : Forces 13 101 11 [3,1,0,6,9,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step244058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244059⟩, True.intro⟩, True.intro⟩, step244060⟩, True.intro⟩, step244061⟩, True.intro⟩, step244062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95294 : Forces 13 101 10 [3,1,0,6,9,0,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159792
  decide +kernel

theorem step244063 : Forces 13 101 12 [3,1,0,6,0,9,5,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step244064 : Forces 13 101 12 [3,1,11,6,0,9,5,0,7,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step339911 : Forces 13 101 13 [3,1,0,6,11,9,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step339912 : Forces 13 101 13 [3,1,12,6,11,9,5,0,7,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step339913 : Forces 13 101 13 [3,1,0,6,11,9,5,12,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step339914 : Forces 13 101 13 [3,1,0,6,11,9,5,0,7,12,8,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step244065 : Forces 13 101 12 [3,1,0,6,11,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step339911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339913⟩, True.intro⟩, step339914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step339915 : Forces 13 101 13 [3,1,0,6,0,9,5,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step339916 : Forces 13 101 13 [3,1,12,6,0,9,5,11,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step339917 : Forces 13 101 13 [3,1,0,6,12,9,5,11,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step339918 : Forces 13 101 13 [3,1,0,6,0,9,5,11,7,12,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step244066 : Forces 13 101 12 [3,1,0,6,0,9,5,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step339915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step339916⟩, True.intro⟩, step339917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step339918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step244067 : Forces 13 101 12 [3,1,0,6,0,9,5,0,7,11,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159793 : Forces 13 101 11 [3,1,0,6,0,9,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step244063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244064⟩, True.intro⟩, step244065⟩, True.intro⟩, True.intro⟩, step244066⟩, True.intro⟩, step244067⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95295 : Forces 13 101 10 [3,1,0,6,0,9,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159793
  decide +kernel

theorem step244068 : Forces 13 101 12 [3,1,0,6,0,0,5,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step244069 : Forces 13 101 12 [3,1,11,6,0,0,5,9,7,0,8,2] [] Required := by
  refine collision 0 4 6 9 21 ?_
  decide +kernel

theorem step244070 : Forces 13 101 12 [3,1,0,6,11,0,5,9,7,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step244071 : Forces 13 101 12 [3,1,0,6,0,11,5,9,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step244072 : Forces 13 101 12 [3,1,0,6,0,0,5,9,7,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step159794 : Forces 13 101 11 [3,1,0,6,0,0,5,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step244068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step244069⟩, True.intro⟩, step244070⟩, step244071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step244072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95296 : Forces 13 101 10 [3,1,0,6,0,0,5,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159794
  decide +kernel

theorem step95297 : Forces 13 101 10 [3,1,0,6,0,0,5,0,7,9,8,2] [] Required := by
  refine priced 9999 [(345,p 0x64a41c99e39482c518828c2),(345,p 0x54a41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step46450 : Forces 13 101 9 [3,1,0,6,0,0,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step95292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95293⟩, True.intro⟩, step95294⟩, step95295⟩, True.intro⟩, step95296⟩, True.intro⟩, step95297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20352 : Forces 13 101 8 [3,1,0,6,0,0,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46445⟩, True.intro⟩, step46446⟩, step46447⟩, True.intro⟩, step46448⟩, True.intro⟩, step46449⟩, step46450⟩, True.intro⟩
  decide +kernel

end Pure13L101

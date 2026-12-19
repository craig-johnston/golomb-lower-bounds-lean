import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step82444 : Forces 13 101 10 [1,5,0,0,0,0,4,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step82445 : Forces 13 101 10 [1,5,9,0,0,0,4,3,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x5494a46962108)] ?_
  decide +kernel

theorem step221222 : Forces 13 101 12 [1,5,0,9,0,0,4,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step221223 : Forces 13 101 12 [1,5,11,9,0,0,4,3,0,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x32a92940949c89a2948)] ?_
  decide +kernel

theorem step314506 : Forces 13 101 13 [1,5,0,9,11,0,4,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384921 : Forces 13 101 14 [1,5,12,9,11,0,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384922 : Forces 13 101 14 [1,5,12,9,11,13,4,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384923 : Forces 13 101 14 [1,5,12,9,11,0,4,3,13,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step384924 : Forces 13 101 14 [1,5,12,9,11,0,4,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step314507 : Forces 13 101 13 [1,5,12,9,11,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384922⟩, True.intro⟩, True.intro⟩, step384923⟩, step384924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384925 : Forces 13 101 14 [1,5,0,9,11,12,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384926 : Forces 13 101 14 [1,5,13,9,11,12,4,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step384927 : Forces 13 101 14 [1,5,0,9,11,12,4,3,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384928 : Forces 13 101 14 [1,5,0,9,11,12,4,3,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step314508 : Forces 13 101 13 [1,5,0,9,11,12,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384927⟩, step384928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314509 : Forces 13 101 13 [1,5,0,9,11,0,4,3,12,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step314510 : Forces 13 101 13 [1,5,0,9,11,0,4,3,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step221224 : Forces 13 101 12 [1,5,0,9,11,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314507⟩, True.intro⟩, True.intro⟩, step314508⟩, True.intro⟩, True.intro⟩, step314509⟩, step314510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314511 : Forces 13 101 13 [1,5,0,9,0,11,4,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step314512 : Forces 13 101 13 [1,5,12,9,0,11,4,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 18 ?_
  decide +kernel

theorem step384929 : Forces 13 101 14 [1,5,0,9,12,11,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384930 : Forces 13 101 14 [1,5,13,9,12,11,4,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step384931 : Forces 13 101 14 [1,5,0,9,12,11,4,3,13,0,8,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520628e3c518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step384932 : Forces 13 101 14 [1,5,0,9,12,11,4,3,0,13,8,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step314513 : Forces 13 101 13 [1,5,0,9,12,11,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384931⟩, step384932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314514 : Forces 13 101 13 [1,5,0,9,0,11,4,3,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step384933 : Forces 13 101 14 [1,5,0,9,0,11,4,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step384934 : Forces 13 101 14 [1,5,13,9,0,11,4,3,0,12,8,2] [] Required := by
  refine collision 2 4 9 12 22 ?_
  decide +kernel

theorem step384935 : Forces 13 101 14 [1,5,0,9,13,11,4,3,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384936 : Forces 13 101 14 [1,5,0,9,0,11,4,3,13,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step314515 : Forces 13 101 13 [1,5,0,9,0,11,4,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384934⟩, True.intro⟩, step384935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221225 : Forces 13 101 12 [1,5,0,9,0,11,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314512⟩, True.intro⟩, step314513⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314514⟩, step314515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221226 : Forces 13 101 12 [1,5,0,9,0,0,4,3,11,0,8,2] [] Required := by
  refine priced 9999 [(714,p 0x19314918a40c51c9a641482c518828c2),(179,p 0xc94a48a520896294824418820c2),(536,p 0xa528896294824318818c2)] ?_
  decide +kernel

theorem step314516 : Forces 13 101 13 [1,5,0,9,0,0,4,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314517 : Forces 13 101 13 [1,5,12,9,0,0,4,3,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step314518 : Forces 13 101 13 [1,5,0,9,12,0,4,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step314519 : Forces 13 101 13 [1,5,0,9,0,12,4,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step314520 : Forces 13 101 13 [1,5,0,9,0,0,4,3,12,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step221227 : Forces 13 101 12 [1,5,0,9,0,0,4,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step314516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314517⟩, True.intro⟩, step314518⟩, step314519⟩, True.intro⟩, True.intro⟩, step314520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143260 : Forces 13 101 11 [1,5,0,9,0,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step221222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221223⟩, True.intro⟩, step221224⟩, step221225⟩, True.intro⟩, True.intro⟩, step221226⟩, step221227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82446 : Forces 13 101 10 [1,5,0,9,0,0,4,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143260
  decide +kernel

theorem step221228 : Forces 13 101 12 [1,5,0,0,9,0,4,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314521 : Forces 13 101 13 [1,5,11,0,9,0,4,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step384937 : Forces 13 101 14 [1,5,11,12,9,0,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384938 : Forces 13 101 14 [1,5,11,12,9,13,4,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step384939 : Forces 13 101 14 [1,5,11,12,9,0,4,3,13,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step384940 : Forces 13 101 14 [1,5,11,12,9,0,4,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step314522 : Forces 13 101 13 [1,5,11,12,9,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384938⟩, True.intro⟩, True.intro⟩, step384939⟩, step384940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314523 : Forces 13 101 13 [1,5,11,0,9,12,4,3,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step314524 : Forces 13 101 13 [1,5,11,0,9,0,4,3,12,0,8,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e54931488c41852082902)] ?_
  decide +kernel

theorem step384941 : Forces 13 101 14 [1,5,11,0,9,0,4,3,0,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384942 : Forces 13 101 14 [1,5,11,13,9,0,4,3,0,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step384943 : Forces 13 101 14 [1,5,11,0,9,13,4,3,0,12,8,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step384944 : Forces 13 101 14 [1,5,11,0,9,0,4,3,13,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step314525 : Forces 13 101 13 [1,5,11,0,9,0,4,3,0,12,8,2] [] Required := by
  refine splitGap ?_ step384941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384942⟩, True.intro⟩, step384943⟩, True.intro⟩, True.intro⟩, step384944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221229 : Forces 13 101 12 [1,5,11,0,9,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314522⟩, True.intro⟩, step314523⟩, True.intro⟩, True.intro⟩, step314524⟩, step314525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314526 : Forces 13 101 13 [1,5,0,11,9,0,4,3,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384945 : Forces 13 101 14 [1,5,12,11,9,0,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step384946 : Forces 13 101 14 [1,5,12,11,9,13,4,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step384947 : Forces 13 101 14 [1,5,12,11,9,0,4,3,13,0,8,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step384948 : Forces 13 101 14 [1,5,12,11,9,0,4,3,0,13,8,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step314527 : Forces 13 101 13 [1,5,12,11,9,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384946⟩, True.intro⟩, True.intro⟩, step384947⟩, step384948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384949 : Forces 13 101 14 [1,5,0,11,9,12,4,3,0,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step384950 : Forces 13 101 14 [1,5,13,11,9,12,4,3,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step384951 : Forces 13 101 14 [1,5,0,11,9,12,4,3,13,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step384952 : Forces 13 101 14 [1,5,0,11,9,12,4,3,0,13,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step314528 : Forces 13 101 13 [1,5,0,11,9,12,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step384949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step384951⟩, step384952⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314529 : Forces 13 101 13 [1,5,0,11,9,0,4,3,12,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step314530 : Forces 13 101 13 [1,5,0,11,9,0,4,3,0,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step221230 : Forces 13 101 12 [1,5,0,11,9,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step314526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314527⟩, True.intro⟩, True.intro⟩, step314528⟩, True.intro⟩, True.intro⟩, step314529⟩, step314530⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221231 : Forces 13 101 12 [1,5,0,0,9,11,4,3,0,0,8,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step221232 : Forces 13 101 12 [1,5,0,0,9,0,4,3,11,0,8,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51ca92629134518828c2),(416,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step314531 : Forces 13 101 13 [1,5,0,0,9,0,4,3,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step384953 : Forces 13 101 14 [1,5,12,0,9,0,4,3,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422537 : Forces 13 101 15 [1,5,12,13,9,0,4,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422538 : Forces 13 101 15 [1,5,12,13,9,14,4,3,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step422539 : Forces 13 101 15 [1,5,12,13,9,0,4,3,14,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step384954 : Forces 13 101 14 [1,5,12,13,9,0,4,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step422537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422538⟩, True.intro⟩, True.intro⟩, step422539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step384955 : Forces 13 101 14 [1,5,12,0,9,13,4,3,0,11,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step384956 : Forces 13 101 14 [1,5,12,0,9,0,4,3,13,11,8,2] [] Required := by
  refine priced 11 [(1,p 0x4c931478c41852082902)] ?_
  decide +kernel

theorem step314532 : Forces 13 101 13 [1,5,12,0,9,0,4,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step384953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384954⟩, True.intro⟩, step384955⟩, True.intro⟩, True.intro⟩, step384956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314533 : Forces 13 101 13 [1,5,0,12,9,0,4,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step314534 : Forces 13 101 13 [1,5,0,0,9,12,4,3,0,11,8,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step314535 : Forces 13 101 13 [1,5,0,0,9,0,4,3,12,11,8,2] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step221233 : Forces 13 101 12 [1,5,0,0,9,0,4,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step314531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314532⟩, step314533⟩, True.intro⟩, step314534⟩, True.intro⟩, True.intro⟩, step314535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143261 : Forces 13 101 11 [1,5,0,0,9,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step221228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221229⟩, step221230⟩, True.intro⟩, step221231⟩, True.intro⟩, True.intro⟩, step221232⟩, step221233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82447 : Forces 13 101 10 [1,5,0,0,9,0,4,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143261
  decide +kernel

theorem step82448 : Forces 13 101 10 [1,5,0,0,0,9,4,3,0,0,8,2] [] Required := by
  refine priced 10005 [(417,p 0x32c98940c49c524c4d134518828c2),(1250,p 0x194c94a04a4e34b24318818c2),(833,p 0xa52859218c6),(417,p 0x2108)] ?_
  decide +kernel

theorem step82449 : Forces 13 101 10 [1,5,0,0,0,0,4,3,9,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x326292314814a39344d2c518828c2),(1,p 0x326292314814a39344d2c418820c2),(4,p 0x1a59218c6)] ?_
  decide +kernel

theorem step221234 : Forces 13 101 12 [1,5,0,0,0,0,4,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step221235 : Forces 13 101 12 [1,5,11,0,0,0,4,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step314536 : Forces 13 101 13 [1,5,0,11,0,0,4,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step314537 : Forces 13 101 13 [1,5,12,11,0,0,4,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384957 : Forces 13 101 14 [1,5,0,11,12,0,4,3,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384958 : Forces 13 101 14 [1,5,13,11,12,0,4,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384959 : Forces 13 101 14 [1,5,0,11,12,13,4,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step384960 : Forces 13 101 14 [1,5,0,11,12,0,4,3,13,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step314538 : Forces 13 101 13 [1,5,0,11,12,0,4,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step384957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384958⟩, True.intro⟩, True.intro⟩, step384959⟩, True.intro⟩, True.intro⟩, step384960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314539 : Forces 13 101 13 [1,5,0,11,0,12,4,3,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314540 : Forces 13 101 13 [1,5,0,11,0,0,4,3,12,9,8,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step221236 : Forces 13 101 12 [1,5,0,11,0,0,4,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314537⟩, True.intro⟩, step314538⟩, step314539⟩, True.intro⟩, True.intro⟩, step314540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314541 : Forces 13 101 13 [1,5,0,0,11,0,4,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step314542 : Forces 13 101 13 [1,5,12,0,11,0,4,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step384961 : Forces 13 101 14 [1,5,0,12,11,0,4,3,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step384962 : Forces 13 101 14 [1,5,13,12,11,0,4,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step384963 : Forces 13 101 14 [1,5,0,12,11,13,4,3,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step384964 : Forces 13 101 14 [1,5,0,12,11,0,4,3,13,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step314543 : Forces 13 101 13 [1,5,0,12,11,0,4,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step384961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step384962⟩, True.intro⟩, True.intro⟩, step384963⟩, True.intro⟩, True.intro⟩, step384964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314544 : Forces 13 101 13 [1,5,0,0,11,12,4,3,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step314545 : Forces 13 101 13 [1,5,0,0,11,0,4,3,12,9,8,2] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step221237 : Forces 13 101 12 [1,5,0,0,11,0,4,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314542⟩, step314543⟩, True.intro⟩, step314544⟩, True.intro⟩, True.intro⟩, step314545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221238 : Forces 13 101 12 [1,5,0,0,0,11,4,3,0,9,8,2] [] Required := by
  refine priced 10004 [(417,p 0xc98940c49c524c4512c518828c2),(2083,p 0x264a502c91c318818c2),(3333,p 0x162108)] ?_
  decide +kernel

theorem step221239 : Forces 13 101 12 [1,5,0,0,0,0,4,3,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step143262 : Forces 13 101 11 [1,5,0,0,0,0,4,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step221234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221235⟩, step221236⟩, step221237⟩, step221238⟩, True.intro⟩, True.intro⟩, step221239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82450 : Forces 13 101 10 [1,5,0,0,0,0,4,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step143262
  decide +kernel

theorem step39555 : Forces 13 101 9 [1,5,0,0,0,0,4,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82445⟩, step82446⟩, step82447⟩, step82448⟩, True.intro⟩, True.intro⟩, step82449⟩, step82450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8253 : Forces 13 101 7 [1,0,5,0,0,0,4,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19659312812939344f1483162882),(1,p 0x1965925281293913cd1083122082),(1,p 0x32ca64a503cd14840e1882)] ?_
  decide +kernel

theorem step8254 : Forces 13 101 7 [1,6,5,0,0,0,4,3,0,0,0,2] [] Required := by
  refine collision 0 2 6 8 7 ?_
  decide +kernel

theorem step8255 : Forces 13 101 7 [1,0,5,6,0,0,4,3,0,0,0,2] [] Required := by
  refine priced 10003 [(179,p 0xcb2c98940c49caa241481ca3162882),(446,p 0xcb2c94940a49c89e314814a3122082),(536,p 0xcb2a92940949c89e314814a3122082),(446,p 0xcb2a92940949c89a294814a3122082),(179,p 0x325294)] ?_
  decide +kernel

theorem step8256 : Forces 13 101 7 [1,0,5,0,6,0,4,3,0,0,0,2] [] Required := by
  refine priced 10003 [(625,p 0xcb2c98940c49c99262911c83162882),(313,p 0xcb2a92940949c890628b1483122082),(1250,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step8257 : Forces 13 101 7 [1,0,5,0,0,6,4,3,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step8258 : Forces 13 101 7 [1,0,5,0,0,0,4,3,6,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0xcb26292314818a3934cf1483162882),(139,p 0x659314918a41344f1483162882),(416,p 0x659314918a41344b1483162882),(556,p 0x18b5912c910830e1882)] ?_
  decide +kernel

theorem step8259 : Forces 13 101 7 [1,0,5,0,0,0,4,3,0,6,0,2] [] Required := by
  refine priced 10003 [(390,p 0xc98b51931281893934511c83162882),(649,p 0xc98b517292814939144b1483122082),(65,p 0xc98b515292814939144b1483122082),(390,p 0x3262d43cb10840e1882),(259,p 0x3262d434b10840e1882)] ?_
  decide +kernel

theorem step82451 : Forces 13 101 10 [1,0,5,0,0,0,4,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f1483162882),(1,p 0x65925281293913cd1083122082),(1,p 0xca64a503cd14840e1882)] ?_
  decide +kernel

theorem step82452 : Forces 13 101 10 [1,9,5,0,0,0,4,3,0,0,6,2] [] Required := by
  refine priced 10000 [(3333,p 0xca64a502527225962106),(3334,p 0x294a)] ?_
  decide +kernel

theorem step82453 : Forces 13 101 10 [1,0,5,9,0,0,4,3,0,0,6,2] [] Required := by
  refine priced 10003 [(380,p 0x32c98940c49c9a2414820a3162882),(55,p 0x32c98940c49c9a2394814a3162882),(652,p 0x32a92940949c89e294814a3122082),(435,p 0x195494a04a4e44b14a4122082)] ?_
  decide +kernel

theorem step143263 : Forces 13 101 11 [1,0,5,0,9,0,4,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step314546 : Forces 13 101 13 [1,10,5,0,9,0,4,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step314547 : Forces 13 101 13 [1,10,5,12,9,0,4,3,0,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x32c98940c49c99062883103986),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step314548 : Forces 13 101 13 [1,10,5,0,9,12,4,3,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step314549 : Forces 13 101 13 [1,10,5,0,9,0,4,3,12,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step384965 : Forces 13 101 14 [1,10,5,0,9,0,4,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step384966 : Forces 13 101 14 [1,10,5,13,9,0,4,3,0,12,6,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step384967 : Forces 13 101 14 [1,10,5,0,9,13,4,3,0,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step384968 : Forces 13 101 14 [1,10,5,0,9,0,4,3,13,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step314550 : Forces 13 101 13 [1,10,5,0,9,0,4,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step384965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step384966⟩, True.intro⟩, step384967⟩, True.intro⟩, True.intro⟩, step384968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221240 : Forces 13 101 12 [1,10,5,0,9,0,4,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step314546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step314547⟩, True.intro⟩, step314548⟩, True.intro⟩, True.intro⟩, step314549⟩, step314550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143264 : Forces 13 101 11 [1,10,5,0,9,0,4,3,0,0,6,2] [] Required := by
  refine advance 0 2 ?_ step221240
  decide +kernel

theorem step143265 : Forces 13 101 11 [1,0,5,10,9,0,4,3,0,0,6,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step143266 : Forces 13 101 11 [1,0,5,0,9,10,4,3,0,0,6,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step143267 : Forces 13 101 11 [1,0,5,0,9,0,4,3,10,0,6,2] [] Required := by
  refine priced 10002 [(667,p 0x19314918a40c51c992628f1883162882),(666,p 0xc52888c628b10830e1882)] ?_
  decide +kernel

theorem step221241 : Forces 13 101 12 [1,0,5,0,9,0,4,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step221242 : Forces 13 101 12 [1,11,5,0,9,0,4,3,0,10,6,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step221243 : Forces 13 101 12 [1,0,5,11,9,0,4,3,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step221244 : Forces 13 101 12 [1,0,5,0,9,11,4,3,0,10,6,2] [] Required := by
  refine collision 5 8 9 12 18 ?_
  decide +kernel

theorem step221245 : Forces 13 101 12 [1,0,5,0,9,0,4,3,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 18 ?_
  decide +kernel

theorem step143268 : Forces 13 101 11 [1,0,5,0,9,0,4,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step221241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221242⟩, True.intro⟩, step221243⟩, True.intro⟩, step221244⟩, True.intro⟩, True.intro⟩, step221245⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82454 : Forces 13 101 10 [1,0,5,0,9,0,4,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step143263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143264⟩, True.intro⟩, step143265⟩, True.intro⟩, step143266⟩, True.intro⟩, True.intro⟩, step143267⟩, step143268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82455 : Forces 13 101 10 [1,0,5,0,0,9,4,3,0,0,6,2] [] Required := by
  refine priced 10001 [(430,p 0x32c98940c49c624c4d12083162882),(323,p 0x194c94a04a4e44d1483122082),(215,p 0xca64a5034b10830e1882),(430,p 0xca64a502c910830e1882),(215,p 0x32992940b10840e1882)] ?_
  decide +kernel

theorem step82456 : Forces 13 101 10 [1,0,5,0,0,0,4,3,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x326292314818a3934cf1883162882),(513,p 0x14a5112c910830e1882),(256,p 0x52942c910830e1882)] ?_
  decide +kernel

theorem step143269 : Forces 13 101 11 [1,0,5,0,0,0,4,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f1483162882),(1,p 0x1925281293913cd1083122082),(1,p 0x264a503cd14840e1882)] ?_
  decide +kernel

theorem step143270 : Forces 13 101 11 [1,10,5,0,0,0,4,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step143271 : Forces 13 101 11 [1,0,5,10,0,0,4,3,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step221246 : Forces 13 101 12 [1,0,5,0,10,0,4,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step221247 : Forces 13 101 12 [1,11,5,0,10,0,4,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step221248 : Forces 13 101 12 [1,0,5,11,10,0,4,3,0,9,6,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step221249 : Forces 13 101 12 [1,0,5,0,10,11,4,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step221250 : Forces 13 101 12 [1,0,5,0,10,0,4,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step143272 : Forces 13 101 11 [1,0,5,0,10,0,4,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step221246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step221247⟩, True.intro⟩, step221248⟩, True.intro⟩, step221249⟩, True.intro⟩, True.intro⟩, step221250⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143273 : Forces 13 101 11 [1,0,5,0,0,10,4,3,0,9,6,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143274 : Forces 13 101 11 [1,0,5,0,0,0,4,3,10,9,6,2] [] Required := by
  refine collision 6 9 9 12 17 ?_
  decide +kernel

theorem step82457 : Forces 13 101 10 [1,0,5,0,0,0,4,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step143269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143270⟩, True.intro⟩, step143271⟩, step143272⟩, step143273⟩, True.intro⟩, True.intro⟩, step143274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39556 : Forces 13 101 9 [1,0,5,0,0,0,4,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step82451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82452⟩, True.intro⟩, step82453⟩, step82454⟩, step82455⟩, True.intro⟩, True.intro⟩, step82456⟩, step82457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17815 : Forces 13 101 8 [1,0,5,0,0,0,4,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step39556
  decide +kernel

theorem step8260 : Forces 13 101 7 [1,0,5,0,0,0,4,3,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step17815
  decide +kernel

theorem step3164 : Forces 13 101 6 [1,0,5,0,0,0,4,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8254⟩, True.intro⟩, step8255⟩, step8256⟩, step8257⟩, True.intro⟩, True.intro⟩, step8258⟩, step8259⟩, step8260⟩, True.intro⟩
  decide +kernel

theorem step3165 : Forces 13 101 6 [1,0,0,5,0,0,4,3,0,0,0,2] [] Required := by
  refine priced 9998 [(102,p 0x1965931281893934482906962882),(612,p 0x1965931281693934482906962882),(408,p 0x1965325281293913452904922082),(102,p 0x32c9294912c529048e1882),(205,p 0x32529418c60a1082),(306,p 0x19294a0a1082),(204,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3166 : Forces 13 101 6 [1,0,0,0,5,0,4,3,0,0,0,2] [] Required := by
  refine priced 9999 [(96,p 0x19659312818939524c52289e3882),(577,p 0x19659312818939324c5227962882),(48,p 0x19655292814939120c51e5962882),(48,p 0x19655252812939120c5165922082),(1106,p 0x64a52838a1082),(240,p 0x5ca52838a1082),(433,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3167 : Forces 13 101 6 [1,0,0,0,0,5,4,3,0,0,0,2] [] Required := by
  refine priced 10003 [(309,p 0x19659312818938c4989a689e3882),(26,p 0x19659312818938c4988a27922082),(259,p 0x19655292814938a49889a4922082),(159,p 0x6594c94a069648e1882),(502,p 0x6594c94a069638e1882),(159,p 0x1965325281238e1882),(181,p 0x65925291238a1082),(130,p 0x65525291238a1082),(29,p 0x19294a1238a1082),(312,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step3168 : Forces 13 101 6 [1,0,0,0,0,0,4,3,5,0,0,2] [] Required := by
  refine priced 10002 [(364,p 0x1964c52462903147329a27962882),(181,p 0x1964c524629031472a99e5962882),(61,p 0xcb2629231482689e5962882),(182,p 0xcb2629231482689e5922082),(848,p 0xc5ac59238e1882)] ?_
  decide +kernel

theorem step8261 : Forces 13 101 7 [1,0,0,0,0,0,4,3,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step8262 : Forces 13 101 7 [1,6,0,0,0,0,4,3,0,5,0,2] [] Required := by
  refine collision 0 2 6 8 7 ?_
  decide +kernel

theorem step8263 : Forces 13 101 7 [1,0,6,0,0,0,4,3,0,5,0,2] [] Required := by
  refine priced 10003 [(390,p 0xc98b51931281893934511c83162882),(649,p 0xc98b517292814939144b1483122082),(65,p 0xc98b515292814939144b1483122082),(390,p 0x3262d43cb10840e1882),(259,p 0x3262d434b10840e1882)] ?_
  decide +kernel

theorem step8264 : Forces 13 101 7 [1,0,0,6,0,0,4,3,0,5,0,2] [] Required := by
  refine priced 10000 [(714,p 0xc98b51931281893934482906962882),(715,p 0x19316a1294912c529048e1882),(714,p 0xa1082)] ?_
  decide +kernel

theorem step8265 : Forces 13 101 7 [1,0,0,0,6,0,4,3,0,5,0,2] [] Required := by
  refine priced 10001 [(106,p 0xc98b519312818939528c52289e3882),(532,p 0xc98b519312818939324c5227962882),(107,p 0xc98b519292814939120c5225962882),(1489,p 0xc5ac38a1082),(319,p 0xa1082)] ?_
  decide +kernel

theorem step8266 : Forces 13 101 7 [1,0,0,0,0,6,4,3,0,5,0,2] [] Required := by
  refine priced 9998 [(105,p 0xc98b519312818938c498aa68a24082),(579,p 0xc98b519292814938a49889e6922082),(158,p 0xc98b515292814938a49889a4922082),(474,p 0x3262d44c94a069638e1882),(684,p 0x19316a1238a1082),(421,p 0x38a1082)] ?_
  decide +kernel

theorem step8267 : Forces 13 101 7 [1,0,0,0,0,0,4,3,6,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682689e5962882),(1,p 0x3262d431692279a4922082),(1,p 0x19316a1e69638e1882)] ?_
  decide +kernel

theorem step8268 : Forces 13 101 7 [1,0,0,0,0,0,4,3,0,5,6,2] [] Required := by
  refine priced 9998 [(59,p 0x3262503127328a289a3082),(39,p 0x32625031272e8a27962882),(78,p 0x32625025272289e6962882),(863,p 0x32625025272289a5922082),(1647,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step3169 : Forces 13 101 6 [1,0,0,0,0,0,4,3,0,5,0,2] [] Required := by
  refine splitGap ?_ step8261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8262⟩, step8263⟩, step8264⟩, step8265⟩, step8266⟩, True.intro⟩, True.intro⟩, step8267⟩, True.intro⟩, step8268⟩, True.intro⟩
  decide +kernel

theorem step3170 : Forces 13 101 6 [1,0,0,0,0,0,4,3,0,0,5,2] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step966 : Forces 13 101 5 [1,0,0,0,0,0,0,3,4,0,0,2] [] Required := by
  refine priced 10000 [(74,p 0x32c98a48c520baa9a669a3082),(148,p 0x32c98a48c520aa699a6962882),(297,p 0x32c98a48c520aa689a5962882),(148,p 0x32c98a48c5209a689a5962882),(370,p 0x32c98a48c5209a689a5922082),(222,p 0xc5ac79a59238e1882),(371,p 0xc5ac79a59238a1082),(222,p 0xc5ac318c10840a1082)] ?_
  decide +kernel

theorem step3171 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d464c4a09a689e5962882),(1,p 0x3262d46494a09a279a4922082),(1,p 0x3262d44c94a089e69638e1882)] ?_
  decide +kernel

theorem step17816 : Forces 13 101 8 [1,5,0,0,0,0,0,3,0,4,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step39557 : Forces 13 101 9 [1,5,7,0,0,0,0,3,0,4,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step39558 : Forces 13 101 9 [1,5,7,8,0,0,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step82458 : Forces 13 101 10 [1,5,7,0,8,0,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step82459 : Forces 13 101 10 [1,5,7,9,8,0,0,3,0,4,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a0baa498a20c41061863083182),(104,p 0x3262d464c4a0baa498a1cc40e61863083182),(48,p 0x3262d464c4a0baa418a1cc40e61863083182),(19,p 0xc98b51931282e89062873103986),(200,p 0xc98b51931282e89062863103186),(200,p 0xc98b51931282a89062863103186),(19,p 0xc98b5192d282a89062863103186),(19,p 0x64c5a8c9694114473143188),(57,p 0x3262d464b4a08a2398a),(38,p 0x3262d464a4a08a2398a),(19,p 0x3262d454a4a08a2318a),(915,p 0xc98b50a4a489e318a)] ?_
  decide +kernel

theorem step143275 : Forces 13 101 11 [1,5,7,0,8,9,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143276 : Forces 13 101 11 [1,5,7,10,8,9,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step143277 : Forces 13 101 11 [1,5,7,0,8,9,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143278 : Forces 13 101 11 [1,5,7,0,8,9,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step143279 : Forces 13 101 11 [1,5,7,0,8,9,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step82460 : Forces 13 101 10 [1,5,7,0,8,9,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143276⟩, True.intro⟩, True.intro⟩, step143277⟩, True.intro⟩, step143278⟩, True.intro⟩, step143279⟩, True.intro⟩
  decide +kernel

theorem step82461 : Forces 13 101 10 [1,5,7,0,8,0,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82462 : Forces 13 101 10 [1,5,7,0,8,0,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step82463 : Forces 13 101 10 [1,5,7,0,8,0,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step39559 : Forces 13 101 9 [1,5,7,0,8,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82459⟩, True.intro⟩, step82460⟩, step82461⟩, True.intro⟩, step82462⟩, True.intro⟩, step82463⟩, True.intro⟩
  decide +kernel

theorem step82464 : Forces 13 101 10 [1,5,7,0,0,8,0,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step82465 : Forces 13 101 10 [1,5,7,9,0,8,0,3,0,4,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step143280 : Forces 13 101 11 [1,5,7,0,9,8,0,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step143281 : Forces 13 101 11 [1,5,7,10,9,8,0,3,0,4,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step143282 : Forces 13 101 11 [1,5,7,0,9,8,10,3,0,4,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step143283 : Forces 13 101 11 [1,5,7,0,9,8,0,3,10,4,0,2] [] Required := by
  refine collision 4 6 7 10 17 ?_
  decide +kernel

theorem step143284 : Forces 13 101 11 [1,5,7,0,9,8,0,3,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step82466 : Forces 13 101 10 [1,5,7,0,9,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143281⟩, True.intro⟩, True.intro⟩, step143282⟩, True.intro⟩, step143283⟩, True.intro⟩, step143284⟩, True.intro⟩
  decide +kernel

theorem step82467 : Forces 13 101 10 [1,5,7,0,0,8,9,3,0,4,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step82468 : Forces 13 101 10 [1,5,7,0,0,8,0,3,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step82469 : Forces 13 101 10 [1,5,7,0,0,8,0,3,0,4,9,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step39560 : Forces 13 101 9 [1,5,7,0,0,8,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82465⟩, step82466⟩, True.intro⟩, step82467⟩, True.intro⟩, step82468⟩, True.intro⟩, step82469⟩, True.intro⟩
  decide +kernel

theorem step82470 : Forces 13 101 10 [1,5,7,0,0,0,8,3,0,4,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step82471 : Forces 13 101 10 [1,5,7,9,0,0,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(179,p 0x3262d454a4a0524e45118a40a51852882942),(1428,p 0xc98b51529281293913452902946),(893,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step143285 : Forces 13 101 11 [1,5,7,0,9,0,8,3,0,4,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step143286 : Forces 13 101 11 [1,5,7,10,9,0,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step143287 : Forces 13 101 11 [1,5,7,0,9,10,8,3,0,4,0,2] [] Required := by
  refine priced 10002 [(417,p 0x64c5a8a94940949c68a41842082102),(1250,p 0x64c5a8a94940949c58841842082102),(833,p 0x3262d44c94a02108)] ?_
  decide +kernel

theorem step143288 : Forces 13 101 11 [1,5,7,0,9,0,8,3,10,4,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step143289 : Forces 13 101 11 [1,5,7,0,9,0,8,3,0,4,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step82472 : Forces 13 101 10 [1,5,7,0,9,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step143285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143286⟩, True.intro⟩, step143287⟩, True.intro⟩, True.intro⟩, step143288⟩, True.intro⟩, step143289⟩, True.intro⟩
  decide +kernel

theorem step82473 : Forces 13 101 10 [1,5,7,0,0,9,8,3,0,4,0,2] [] Required := by
  refine priced 10001 [(1471,p 0x19316a2a525025272258841842082102),(294,p 0xc98b51525281a58841842082102),(588,p 0x3262d45494a06922106),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step82474 : Forces 13 101 10 [1,5,7,0,0,0,8,3,9,4,0,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step82475 : Forces 13 101 10 [1,5,7,0,0,0,8,3,0,4,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step39561 : Forces 13 101 9 [1,5,7,0,0,0,8,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step82470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step82471⟩, step82472⟩, step82473⟩, True.intro⟩, True.intro⟩, step82474⟩, True.intro⟩, step82475⟩, True.intro⟩
  decide +kernel

theorem step39562 : Forces 13 101 9 [1,5,7,0,0,0,0,3,8,4,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step39563 : Forces 13 101 9 [1,5,7,0,0,0,0,3,0,4,8,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step17817 : Forces 13 101 8 [1,5,7,0,0,0,0,3,0,4,0,2] [] Required := by
  refine splitGap ?_ step39557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39558⟩, step39559⟩, step39560⟩, step39561⟩, True.intro⟩, step39562⟩, True.intro⟩, step39563⟩, True.intro⟩
  decide +kernel

end Pure13L101

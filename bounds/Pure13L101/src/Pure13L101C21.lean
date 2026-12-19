import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22046 : Forces 13 101 9 [1,2,0,0,0,0,4,0,7,0,6,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22047 : Forces 13 101 9 [1,2,8,0,0,0,4,0,7,0,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49787 : Forces 13 101 10 [1,2,0,8,0,0,4,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49788 : Forces 13 101 10 [1,2,9,8,0,0,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49789 : Forces 13 101 10 [1,2,0,8,9,0,4,0,7,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49790 : Forces 13 101 10 [1,2,0,8,0,9,4,0,7,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step49791 : Forces 13 101 10 [1,2,0,8,0,0,4,9,7,0,6,5] [] Required := by
  refine priced 10002 [(529,p 0x19314918a40b51c9a239482c518828c2),(265,p 0x19314914a40a51c9a239482c518828c2),(158,p 0x64b52499e314824418820c2),(159,p 0x64a52499e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step49792 : Forces 13 101 10 [1,2,0,8,0,0,4,0,7,9,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22048 : Forces 13 101 9 [1,2,0,8,0,0,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49788⟩, True.intro⟩, step49789⟩, step49790⟩, True.intro⟩, step49791⟩, True.intro⟩, step49792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49793 : Forces 13 101 10 [1,2,0,0,8,0,4,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49794 : Forces 13 101 10 [1,2,9,0,8,0,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49795 : Forces 13 101 10 [1,2,0,9,8,0,4,0,7,0,6,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100408 : Forces 13 101 11 [1,2,0,0,8,9,4,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100409 : Forces 13 101 11 [1,2,10,0,8,9,4,0,7,0,6,5] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step100410 : Forces 13 101 11 [1,2,0,10,8,9,4,0,7,0,6,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a499310716830a4144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step100411 : Forces 13 101 11 [1,2,0,0,8,9,4,10,7,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step100412 : Forces 13 101 11 [1,2,0,0,8,9,4,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49796 : Forces 13 101 10 [1,2,0,0,8,9,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step100408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100409⟩, step100410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100411⟩, True.intro⟩, step100412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49797 : Forces 13 101 10 [1,2,0,0,8,0,4,9,7,0,6,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100413 : Forces 13 101 11 [1,2,0,0,8,0,4,0,7,9,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100414 : Forces 13 101 11 [1,2,10,0,8,0,4,0,7,9,6,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step253164 : Forces 13 101 13 [1,2,0,10,8,0,4,0,7,9,6,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step253165 : Forces 13 101 13 [1,2,12,10,8,0,4,0,7,9,6,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step253166 : Forces 13 101 13 [1,2,0,10,8,12,4,0,7,9,6,5] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step253167 : Forces 13 101 13 [1,2,0,10,8,0,4,12,7,9,6,5] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step165801 : Forces 13 101 12 [1,2,0,10,8,0,4,0,7,9,6,5] [] Required := by
  refine splitGap ?_ step253164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253165⟩, True.intro⟩, True.intro⟩, step253166⟩, True.intro⟩, step253167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100415 : Forces 13 101 11 [1,2,0,10,8,0,4,0,7,9,6,5] [] Required := by
  refine advance 10 12 ?_ step165801
  decide +kernel

theorem step100416 : Forces 13 101 11 [1,2,0,0,8,10,4,0,7,9,6,5] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step100417 : Forces 13 101 11 [1,2,0,0,8,0,4,10,7,9,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49798 : Forces 13 101 10 [1,2,0,0,8,0,4,0,7,9,6,5] [] Required := by
  refine splitGap ?_ step100413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100414⟩, step100415⟩, True.intro⟩, step100416⟩, True.intro⟩, step100417⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22049 : Forces 13 101 9 [1,2,0,0,8,0,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49794⟩, step49795⟩, True.intro⟩, step49796⟩, True.intro⟩, step49797⟩, True.intro⟩, step49798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49799 : Forces 13 101 10 [1,2,0,0,0,8,4,0,7,0,6,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49800 : Forces 13 101 10 [1,2,9,0,0,8,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49801 : Forces 13 101 10 [1,2,0,9,0,8,4,0,7,0,6,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100418 : Forces 13 101 11 [1,2,0,0,9,8,4,0,7,0,6,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100419 : Forces 13 101 11 [1,2,10,0,9,8,4,0,7,0,6,5] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step100420 : Forces 13 101 11 [1,2,0,10,9,8,4,0,7,0,6,5] [] Required := by
  refine priced 4998 [(128,p 0xc98a499310716830a4144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step100421 : Forces 13 101 11 [1,2,0,0,9,8,4,10,7,0,6,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step100422 : Forces 13 101 11 [1,2,0,0,9,8,4,0,7,10,6,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49802 : Forces 13 101 10 [1,2,0,0,9,8,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step100418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100419⟩, step100420⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100421⟩, True.intro⟩, step100422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49803 : Forces 13 101 10 [1,2,0,0,0,8,4,9,7,0,6,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49804 : Forces 13 101 10 [1,2,0,0,0,8,4,0,7,9,6,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step22050 : Forces 13 101 9 [1,2,0,0,0,8,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step49799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49800⟩, step49801⟩, step49802⟩, True.intro⟩, True.intro⟩, step49803⟩, True.intro⟩, step49804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22051 : Forces 13 101 9 [1,2,0,0,0,0,4,8,7,0,6,5] [] Required := by
  refine priced 9999 [(625,p 0x326292314816a3934d12c518828c2),(208,p 0x326292314816a3933cd2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step22052 : Forces 13 101 9 [1,2,0,0,0,0,4,0,7,8,6,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10347 : Forces 13 101 8 [1,2,0,0,0,0,4,0,7,0,6,5] [] Required := by
  refine splitGap ?_ step22046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22047⟩, step22048⟩, step22049⟩, step22050⟩, True.intro⟩, step22051⟩, True.intro⟩, step22052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22053 : Forces 13 101 9 [1,2,0,0,0,0,4,0,0,7,6,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22054 : Forces 13 101 9 [1,2,8,0,0,0,4,0,0,7,6,5] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49805 : Forces 13 101 10 [1,2,0,8,0,0,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49806 : Forces 13 101 10 [1,2,9,8,0,0,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100423 : Forces 13 101 11 [1,2,0,8,9,0,4,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100424 : Forces 13 101 11 [1,2,10,8,9,0,4,0,0,7,6,5] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step253168 : Forces 13 101 13 [1,2,0,8,9,10,4,0,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step253169 : Forces 13 101 13 [1,2,12,8,9,10,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432163 : Forces 13 101 16 [1,2,0,8,9,10,4,12,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432164 : Forces 13 101 16 [1,2,15,8,9,10,4,12,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432165 : Forces 13 101 16 [1,2,0,8,9,10,4,12,15,7,6,5] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step403941 : Forces 13 101 15 [1,2,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine splitGap ?_ step432163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432164⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349088 : Forces 13 101 14 [1,2,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step403941
  decide +kernel

theorem step253170 : Forces 13 101 13 [1,2,0,8,9,10,4,12,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349088
  decide +kernel

theorem step253171 : Forces 13 101 13 [1,2,0,8,9,10,4,0,12,7,6,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step165802 : Forces 13 101 12 [1,2,0,8,9,10,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step253168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253170⟩, step253171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100425 : Forces 13 101 11 [1,2,0,8,9,10,4,0,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165802
  decide +kernel

theorem step253172 : Forces 13 101 13 [1,2,0,8,9,0,4,10,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253173 : Forces 13 101 13 [1,2,12,8,9,0,4,10,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432166 : Forces 13 101 16 [1,2,0,8,9,12,4,10,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432167 : Forces 13 101 16 [1,2,15,8,9,12,4,10,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432168 : Forces 13 101 16 [1,2,0,8,9,12,4,10,15,7,6,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step403942 : Forces 13 101 15 [1,2,0,8,9,12,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step432166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432168⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349089 : Forces 13 101 14 [1,2,0,8,9,12,4,10,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403942
  decide +kernel

theorem step253174 : Forces 13 101 13 [1,2,0,8,9,12,4,10,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349089
  decide +kernel

theorem step253175 : Forces 13 101 13 [1,2,0,8,9,0,4,10,12,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165803 : Forces 13 101 12 [1,2,0,8,9,0,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step253172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253173⟩, True.intro⟩, True.intro⟩, step253174⟩, True.intro⟩, True.intro⟩, step253175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100426 : Forces 13 101 11 [1,2,0,8,9,0,4,10,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165803
  decide +kernel

theorem step100427 : Forces 13 101 11 [1,2,0,8,9,0,4,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step49807 : Forces 13 101 10 [1,2,0,8,9,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step100423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100424⟩, True.intro⟩, True.intro⟩, step100425⟩, True.intro⟩, step100426⟩, step100427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49808 : Forces 13 101 10 [1,2,0,8,0,9,4,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49809 : Forces 13 101 10 [1,2,0,8,0,0,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49810 : Forces 13 101 10 [1,2,0,8,0,0,4,0,9,7,6,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22055 : Forces 13 101 9 [1,2,0,8,0,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49806⟩, True.intro⟩, step49807⟩, step49808⟩, True.intro⟩, step49809⟩, step49810⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49811 : Forces 13 101 10 [1,2,0,0,8,0,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49812 : Forces 13 101 10 [1,2,9,0,8,0,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100428 : Forces 13 101 11 [1,2,0,9,8,0,4,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100429 : Forces 13 101 11 [1,2,10,9,8,0,4,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100430 : Forces 13 101 11 [1,2,0,9,8,10,4,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step253176 : Forces 13 101 13 [1,2,0,9,8,0,4,10,0,7,6,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step253177 : Forces 13 101 13 [1,2,12,9,8,0,4,10,0,7,6,5] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432169 : Forces 13 101 16 [1,2,0,9,8,12,4,10,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432170 : Forces 13 101 16 [1,2,15,9,8,12,4,10,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step432171 : Forces 13 101 16 [1,2,0,9,8,12,4,10,15,7,6,5] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step403943 : Forces 13 101 15 [1,2,0,9,8,12,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step432169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349090 : Forces 13 101 14 [1,2,0,9,8,12,4,10,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403943
  decide +kernel

theorem step253178 : Forces 13 101 13 [1,2,0,9,8,12,4,10,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349090
  decide +kernel

theorem step253179 : Forces 13 101 13 [1,2,0,9,8,0,4,10,12,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step165804 : Forces 13 101 12 [1,2,0,9,8,0,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step253176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253177⟩, True.intro⟩, True.intro⟩, step253178⟩, True.intro⟩, True.intro⟩, step253179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100431 : Forces 13 101 11 [1,2,0,9,8,0,4,10,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165804
  decide +kernel

theorem step100432 : Forces 13 101 11 [1,2,0,9,8,0,4,0,10,7,6,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step49813 : Forces 13 101 10 [1,2,0,9,8,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step100428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100429⟩, True.intro⟩, True.intro⟩, step100430⟩, True.intro⟩, step100431⟩, step100432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49814 : Forces 13 101 10 [1,2,0,0,8,9,4,0,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49815 : Forces 13 101 10 [1,2,0,0,8,0,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step100433 : Forces 13 101 11 [1,2,0,0,8,0,4,0,9,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100434 : Forces 13 101 11 [1,2,10,0,8,0,4,0,9,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100435 : Forces 13 101 11 [1,2,0,10,8,0,4,0,9,7,6,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100436 : Forces 13 101 11 [1,2,0,0,8,10,4,0,9,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step100437 : Forces 13 101 11 [1,2,0,0,8,0,4,10,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49816 : Forces 13 101 10 [1,2,0,0,8,0,4,0,9,7,6,5] [] Required := by
  refine splitGap ?_ step100433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100434⟩, step100435⟩, True.intro⟩, step100436⟩, True.intro⟩, step100437⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22056 : Forces 13 101 9 [1,2,0,0,8,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49812⟩, step49813⟩, True.intro⟩, step49814⟩, True.intro⟩, step49815⟩, step49816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49817 : Forces 13 101 10 [1,2,0,0,0,8,4,0,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49818 : Forces 13 101 10 [1,2,9,0,0,8,4,0,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100438 : Forces 13 101 11 [1,2,0,9,0,8,4,0,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100439 : Forces 13 101 11 [1,2,10,9,0,8,4,0,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step100440 : Forces 13 101 11 [1,2,0,9,10,8,4,0,0,7,6,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step432172 : Forces 13 101 16 [1,2,0,9,0,8,4,10,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step432173 : Forces 13 101 16 [1,2,15,9,0,8,4,10,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step444539 : Forces 13 101 17 [1,2,0,9,15,8,4,10,0,7,6,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444540 : Forces 13 101 17 [1,2,16,9,15,8,4,10,0,7,6,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step444541 : Forces 13 101 17 [1,2,0,9,15,8,4,10,16,7,6,5] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step432174 : Forces 13 101 16 [1,2,0,9,15,8,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step444539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432175 : Forces 13 101 16 [1,2,0,9,0,8,4,10,15,7,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step403944 : Forces 13 101 15 [1,2,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine splitGap ?_ step432172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432173⟩, True.intro⟩, step432174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349091 : Forces 13 101 14 [1,2,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step403944
  decide +kernel

theorem step253180 : Forces 13 101 13 [1,2,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349091
  decide +kernel

theorem step165805 : Forces 13 101 12 [1,2,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step253180
  decide +kernel

theorem step100441 : Forces 13 101 11 [1,2,0,9,0,8,4,10,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165805
  decide +kernel

theorem step100442 : Forces 13 101 11 [1,2,0,9,0,8,4,0,10,7,6,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49819 : Forces 13 101 10 [1,2,0,9,0,8,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step100438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100439⟩, True.intro⟩, step100440⟩, True.intro⟩, True.intro⟩, step100441⟩, step100442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49820 : Forces 13 101 10 [1,2,0,0,9,8,4,0,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step49821 : Forces 13 101 10 [1,2,0,0,0,8,4,9,0,7,6,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49822 : Forces 13 101 10 [1,2,0,0,0,8,4,0,9,7,6,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step22057 : Forces 13 101 9 [1,2,0,0,0,8,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step49817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49818⟩, step49819⟩, step49820⟩, True.intro⟩, True.intro⟩, step49821⟩, step49822⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49823 : Forces 13 101 10 [1,2,0,0,0,0,4,8,0,7,6,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step49824 : Forces 13 101 10 [1,2,9,0,0,0,4,8,0,7,6,5] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100443 : Forces 13 101 11 [1,2,0,9,0,0,4,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100444 : Forces 13 101 11 [1,2,10,9,0,0,4,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403945 : Forces 13 101 15 [1,2,0,9,10,0,4,8,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step403946 : Forces 13 101 15 [1,2,14,9,10,0,4,8,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0x64b4a0524e4483143988),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step403947 : Forces 13 101 15 [1,2,0,9,10,14,4,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step403948 : Forces 13 101 15 [1,2,0,9,10,0,4,8,14,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349092 : Forces 13 101 14 [1,2,0,9,10,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step403945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403946⟩, True.intro⟩, True.intro⟩, step403947⟩, True.intro⟩, True.intro⟩, step403948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253181 : Forces 13 101 13 [1,2,0,9,10,0,4,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349092
  decide +kernel

theorem step165806 : Forces 13 101 12 [1,2,0,9,10,0,4,8,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253181
  decide +kernel

theorem step100445 : Forces 13 101 11 [1,2,0,9,10,0,4,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165806
  decide +kernel

theorem step432176 : Forces 13 101 16 [1,2,0,9,0,10,4,8,0,7,6,5] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step432177 : Forces 13 101 16 [1,2,15,9,0,10,4,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step444542 : Forces 13 101 17 [1,2,0,9,15,10,4,8,0,7,6,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444543 : Forces 13 101 17 [1,2,16,9,15,10,4,8,0,7,6,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step444544 : Forces 13 101 17 [1,2,0,9,15,10,4,8,16,7,6,5] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step432178 : Forces 13 101 16 [1,2,0,9,15,10,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step444542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step432179 : Forces 13 101 16 [1,2,0,9,0,10,4,8,15,7,6,5] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step403949 : Forces 13 101 15 [1,2,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step432176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432177⟩, True.intro⟩, step432178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432179⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349093 : Forces 13 101 14 [1,2,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine advance 5 7 ?_ step403949
  decide +kernel

theorem step253182 : Forces 13 101 13 [1,2,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349093
  decide +kernel

theorem step165807 : Forces 13 101 12 [1,2,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253182
  decide +kernel

theorem step100446 : Forces 13 101 11 [1,2,0,9,0,10,4,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165807
  decide +kernel

theorem step100447 : Forces 13 101 11 [1,2,0,9,0,0,4,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49825 : Forces 13 101 10 [1,2,0,9,0,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step100443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100444⟩, True.intro⟩, step100445⟩, step100446⟩, True.intro⟩, True.intro⟩, step100447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100448 : Forces 13 101 11 [1,2,0,0,9,0,4,8,0,7,6,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100449 : Forces 13 101 11 [1,2,10,0,9,0,4,8,0,7,6,5] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step403950 : Forces 13 101 15 [1,2,0,10,9,0,4,8,0,7,6,5] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step403951 : Forces 13 101 15 [1,2,14,10,9,0,4,8,0,7,6,5] [] Required := by
  refine priced 10 [(1,p 0x64b4a0524e4483143988),(1,p 0x94a4398c)] ?_
  decide +kernel

theorem step403952 : Forces 13 101 15 [1,2,0,10,9,14,4,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step403953 : Forces 13 101 15 [1,2,0,10,9,0,4,8,14,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step349094 : Forces 13 101 14 [1,2,0,10,9,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step403950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403951⟩, True.intro⟩, True.intro⟩, step403952⟩, True.intro⟩, True.intro⟩, step403953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253183 : Forces 13 101 13 [1,2,0,10,9,0,4,8,0,7,6,5] [] Required := by
  refine advance 9 11 ?_ step349094
  decide +kernel

theorem step165808 : Forces 13 101 12 [1,2,0,10,9,0,4,8,0,7,6,5] [] Required := by
  refine advance 6 8 ?_ step253183
  decide +kernel

theorem step100450 : Forces 13 101 11 [1,2,0,10,9,0,4,8,0,7,6,5] [] Required := by
  refine advance 10 12 ?_ step165808
  decide +kernel

theorem step100451 : Forces 13 101 11 [1,2,0,0,9,10,4,8,0,7,6,5] [] Required := by
  refine priced 10000 [(3333,p 0x992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step100452 : Forces 13 101 11 [1,2,0,0,9,0,4,8,10,7,6,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49826 : Forces 13 101 10 [1,2,0,0,9,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step100448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100449⟩, step100450⟩, True.intro⟩, step100451⟩, True.intro⟩, True.intro⟩, step100452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49827 : Forces 13 101 10 [1,2,0,0,0,9,4,8,0,7,6,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49828 : Forces 13 101 10 [1,2,0,0,0,0,4,8,9,7,6,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step22058 : Forces 13 101 9 [1,2,0,0,0,0,4,8,0,7,6,5] [] Required := by
  refine splitGap ?_ step49823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49824⟩, step49825⟩, step49826⟩, step49827⟩, True.intro⟩, True.intro⟩, step49828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22059 : Forces 13 101 9 [1,2,0,0,0,0,4,0,8,7,6,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10348 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,7,6,5] [] Required := by
  refine splitGap ?_ step22053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22054⟩, step22055⟩, step22056⟩, step22057⟩, True.intro⟩, step22058⟩, step22059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1462 : Forces 13 101 6 [1,2,0,0,0,0,0,4,0,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2cb262504d344f2c518828c2),(1,p 0xcb2cb24a504d13cd24418820c2),(1,p 0xcb2ca64a5044f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1463 : Forces 13 101 6 [1,2,5,0,0,0,0,4,0,0,0,0] [] Required := by
  refine priced 9999 [(96,p 0x6596592d282a9a278c41862083102),(385,p 0x65965929282689e68a41852082902),(384,p 0x65965725282689e58841842082102),(289,p 0x65965525282289e58841842082102),(384,p 0x65965525282279a58841842082102),(1026,p 0x196554c94a079a294a),(353,p 0x6575494a479a294a),(448,p 0x18c60a52879a294a)] ?_
  decide +kernel

theorem step1464 : Forces 13 101 6 [1,2,0,5,0,0,0,4,0,0,0,0] [] Required := by
  refine priced 9998 [(357,p 0x65965931282eaa2414834618830c2),(357,p 0x65965931282a9a2394834518828c2),(179,p 0x65965729282289a314824418820c2),(178,p 0x659655252822896294824418820c2),(358,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step1465 : Forces 13 101 6 [1,2,0,0,5,0,0,4,0,0,0,0] [] Required := by
  refine priced 99 [(3,p 0x65965931282e992629134618830c2),(1,p 0x65965931282a992628d2c518828c2),(4,p 0x6596592d282a890628d2c518828c2),(6,p 0x65965325282278c628b1c318818c2),(2,p 0x195ca528318c),(10,p 0x325ad6)] ?_
  decide +kernel

theorem step4131 : Forces 13 101 7 [1,2,0,0,0,5,0,4,0,0,0,0] [6] Required := by
  refine priced 18 [(1,p 0x65965931282649cc44f2c518828c2),(1,p 0x65965925282641cc3cd24418820c2),(1,p 0x65965325282239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4132 : Forces 13 101 7 [1,2,6,0,0,5,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(139,p 0x32cb2c98941728e62688c41862083102),(278,p 0x32cb2c98941524e62278c41862083102),(139,p 0x32cb2c96941324e62268841842082102),(138,p 0x32cb2b94941320e62268841842082102),(417,p 0x32cb2b94941120e61e68841842082102),(278,p 0x32cb2a92941120e61a2108),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step4133 : Forces 13 101 7 [1,2,0,6,0,5,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(139,p 0x32cb2c98941728e626414834618830c2),(278,p 0x32cb2c98941524e622394834618830c2),(139,p 0x32cb2c96941324e622314824418820c2),(138,p 0x32cb2b94941320e622314824418820c2),(417,p 0x32cb2b94941120e61e314824418820c2),(278,p 0xcb2caa4a50448398314a1c318818c2),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step4134 : Forces 13 101 7 [1,2,0,0,6,5,0,4,0,0,0,0] [] Required := by
  refine priced 10002 [(139,p 0x32cb2c98941728e612729134618830c2),(278,p 0x32cb2c98941524e610728f34618830c2),(139,p 0x32cb2c96941324e610728d24418820c2),(138,p 0x32cb2b94941320e610728d24418820c2),(417,p 0x32cb2b94941120e60e728d24418820c2),(278,p 0x196595494a089073091c318818c2),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step4135 : Forces 13 101 7 [1,2,0,0,0,5,6,4,0,0,0,0] [] Required := by
  refine priced 9999 [(61,p 0x32cb2c98940c49c524c45134618830c2),(121,p 0x32cb2c98940b49c524c45134618830c2),(60,p 0x32cb2c98940b49c524c4512c518828c2),(485,p 0x32cb2c96940a49c4a4c44d2c518828c2),(485,p 0x196595494a04a4e44b24418820c2),(727,p 0xcae5294),(1697,p 0x325ad6)] ?_
  decide +kernel

theorem step4136 : Forces 13 101 7 [1,2,0,0,0,5,0,4,6,0,0,0] [] Required := by
  refine priced 10002 [(139,p 0x32cb2629231482e51cc4d134618830c2),(278,p 0x32cb2629231482a49cc44f34618830c2),(139,p 0x32cb262922d482649cc44d24418820c2),(138,p 0x32cb25a9229482641cc44d24418820c2),(417,p 0x32cb25a9229482241cc3cd24418820c2),(278,p 0x1965929492241cc3491c318818c2),(1667,p 0x325ad6)] ?_
  decide +kernel

theorem step4137 : Forces 13 101 7 [1,2,0,0,0,5,0,4,0,6,0,0] [] Required := by
  refine priced 10003 [(556,p 0x32c98b51931282a49cc44f2c518828c2),(555,p 0x32c98b51729282241cc3cd24418820c2),(556,p 0x32c98b51325282239cc34b1c318818c2),(555,p 0x325ad6)] ?_
  decide +kernel

theorem step4138 : Forces 13 101 7 [1,2,0,0,0,5,0,4,0,0,6,0] [] Required := by
  refine priced 10002 [(139,p 0x32631665931282e51cc4d134618830c2),(278,p 0x32631665931282a49cc44f34618830c2),(139,p 0x3263166592d282649cc44d24418820c2),(138,p 0x32631665729282641cc44d24418820c2),(417,p 0x32631665729282241cc3cd24418820c2),(278,p 0x32631665525282241cc3491c318818c2),(1667,p 0x6318)] ?_
  decide +kernel

theorem step10349 : Forces 13 101 8 [1,2,0,0,0,5,0,4,0,0,0,6] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10350 : Forces 13 101 8 [1,2,7,0,0,5,0,4,0,0,0,6] [] Required := by
  refine priced 9999 [(595,p 0xcb2c98941524e62268c41862083102),(476,p 0xcb2a92941120e61a48841842082102),(417,p 0xcae992941120e61a2108),(119,p 0x32b92948f1ce61a2108),(417,p 0x32a92948f1ce61a2108),(655,p 0xbaa4a52)] ?_
  decide +kernel

theorem step10351 : Forces 13 101 8 [1,2,0,7,0,5,0,4,0,0,0,6] [] Required := by
  refine priced 9997 [(526,p 0xcb2c98941728e622414834618830c2),(176,p 0xcb2b94941320e61e314824418820c2),(263,p 0xcb2b94941320e61a314824418820c2),(175,p 0xcb2a92941120e61a314824418820c2),(88,p 0x5ca52839ce),(263,p 0x2e5294)] ?_
  decide +kernel

theorem step10352 : Forces 13 101 8 [1,2,0,0,7,5,0,4,0,0,0,6] [] Required := by
  refine priced 10003 [(614,p 0xcb2c98941528e612729134618830c2),(88,p 0xcb2c98941528e612728d34618830c2),(351,p 0x6594c94a088e73091c318818c2),(175,p 0xcaa4a521c318818c2),(1053,p 0x2e5294)] ?_
  decide +kernel

theorem step10353 : Forces 13 101 8 [1,2,0,0,0,5,7,4,0,0,0,6] [] Required := by
  refine priced 10005 [(233,p 0xcb2c98940c49c624c5513c618830c2),(232,p 0xcb2c96940a49c524c44f24418820c2),(698,p 0x6595494a04a4e3cd24418820c2),(465,p 0xcae4a523491c318818c2),(232,p 0x5ca5282108)] ?_
  decide +kernel

theorem step10354 : Forces 13 101 8 [1,2,0,0,0,5,0,4,7,0,0,6] [] Required := by
  refine priced 10003 [(385,p 0xcb2629231482e51cc4cf34618830c2),(288,p 0xcb2629231482a51cc44d34618830c2),(96,p 0xcb2629231482a51cc44d24418820c2),(193,p 0xcb25a9229482649cc34b24418820c2),(192,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step10355 : Forces 13 101 8 [1,2,0,0,0,5,0,4,0,7,0,6] [] Required := by
  refine priced 10001 [(280,p 0xc98b51931282e51cc45134618830c2),(31,p 0xc98b51931282e51cc44f34618830c2),(310,p 0xc98b51931282a51cc44f34618830c2),(31,p 0xc98b51931282a51cc44f34518828c2),(187,p 0xc98b51529282241cc34b24418820c2),(372,p 0xc98b51525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step22060 : Forces 13 101 9 [1,2,0,0,0,5,0,4,0,0,7,6] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22061 : Forces 13 101 9 [1,2,8,0,0,5,0,4,0,0,7,6] [] Required := by
  refine priced 10002 [(1429,p 0x32a92941120e61a58841842082102),(1428,p 0x2e992940f1ce61a2108),(1429,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step22062 : Forces 13 101 9 [1,2,0,8,0,5,0,4,0,0,7,6] [] Required := by
  refine priced 10003 [(417,p 0x32c98941728e622414834618830c2),(416,p 0x32b94941320e61e314824418820c2),(417,p 0x32b94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step22063 : Forces 13 101 9 [1,2,0,0,8,5,0,4,0,0,7,6] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step22064 : Forces 13 101 9 [1,2,0,0,0,5,8,4,0,0,7,6] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step22065 : Forces 13 101 9 [1,2,0,0,0,5,0,4,8,0,7,6] [] Required := by
  refine priced 10003 [(513,p 0x32629231482a51cc4cf34618830c2),(513,p 0x3262922d482649cc3cd24418820c2),(256,p 0xa52839ce2c91c318818c2)] ?_
  decide +kernel

theorem step49829 : Forces 13 101 10 [1,2,0,0,0,5,0,4,0,8,7,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step49830 : Forces 13 101 10 [1,2,9,0,0,5,0,4,0,8,7,6] [] Required := by
  refine priced 10002 [(1429,p 0xa94941120e61a58841842082102),(714,p 0xa9294111ce61a2108),(2143,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step49831 : Forces 13 101 10 [1,2,0,9,0,5,0,4,0,8,7,6] [] Required := by
  refine priced 10003 [(417,p 0xc98941728e622414834618830c2),(416,p 0xb94941320e61e314824418820c2),(417,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step49832 : Forces 13 101 10 [1,2,0,0,9,5,0,4,0,8,7,6] [] Required := by
  refine priced 10002 [(370,p 0xc98941728e612729134618830c2),(371,p 0xc98941524e610728d34618830c2),(370,p 0x4c94a089073091c318818c2)] ?_
  decide +kernel

theorem step49833 : Forces 13 101 10 [1,2,0,0,0,5,9,4,0,8,7,6] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49834 : Forces 13 101 10 [1,2,0,0,0,5,0,4,9,8,7,6] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step22066 : Forces 13 101 9 [1,2,0,0,0,5,0,4,0,8,7,6] [] Required := by
  refine splitGap ?_ step49829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49830⟩, step49831⟩, step49832⟩, True.intro⟩, step49833⟩, True.intro⟩, step49834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10356 : Forces 13 101 8 [1,2,0,0,0,5,0,4,0,0,7,6] [] Required := by
  refine splitGap ?_ step22060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22061⟩, step22062⟩, step22063⟩, True.intro⟩, step22064⟩, True.intro⟩, step22065⟩, step22066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4139 : Forces 13 101 7 [1,2,0,0,0,5,0,4,0,0,0,6] [] Required := by
  refine splitGap ?_ step10349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10350⟩, step10351⟩, step10352⟩, True.intro⟩, step10353⟩, True.intro⟩, step10354⟩, step10355⟩, step10356⟩, True.intro⟩
  decide +kernel

theorem step1466 : Forces 13 101 6 [1,2,0,0,0,5,0,4,0,0,0,0] [] Required := by
  refine splitGap ?_ step4131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4132⟩, step4133⟩, step4134⟩, True.intro⟩, step4135⟩, True.intro⟩, step4136⟩, step4137⟩, step4138⟩, step4139⟩
  decide +kernel

theorem step1467 : Forces 13 101 6 [1,2,0,0,0,0,5,4,0,0,0,0] [] Required := by
  refine priced 10004 [(556,p 0x65965931281693934512c518828c2),(555,p 0x65965525281293913cb24418820c2),(556,p 0x32cb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step1468 : Forces 13 101 6 [1,2,0,0,0,0,0,4,5,0,0,0] [] Required := by
  refine priced 10005 [(39,p 0x65964c52462906574cf2c518828c2),(827,p 0x65964c52462904d344f2c518828c2),(38,p 0x65964c52462904d344d2c418820c2),(138,p 0x65964c52462904d344d24418820c2),(48,p 0x65964c52462904d334924418820c2),(56,p 0x3262d64d13491c318818c2),(219,p 0x64c5ac318c1c318818c2)] ?_
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20673 : Forces 13 101 8 [4,1,0,0,0,3,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20674 : Forces 13 101 8 [4,1,7,0,0,3,0,0,6,0,0,2] [] Required := by
  refine priced 8 [(1,p 0xcb2629255324e61e68a41852082102),(1,p 0x32529444739c294a)] ?_
  decide +kernel

theorem step20675 : Forces 13 101 8 [4,1,0,7,0,3,0,0,6,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0xcb2629265524e622394834618830c2),(416,p 0xcb2629255324e61e394824418820c2),(417,p 0xcb2629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step20676 : Forces 13 101 8 [4,1,0,0,7,3,0,0,6,0,0,2] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step20677 : Forces 13 101 8 [4,1,0,0,0,3,7,0,6,0,0,2] [] Required := by
  refine priced 10003 [(105,p 0xcb2629264c41c620c5533c718838c2),(106,p 0xcb2629264a41c520c4cf3c718830c2),(736,p 0xcb262924c941c4a0c3cd24418820c2),(421,p 0xcb262924c941c420c3cd24418818c2),(211,p 0x32529418a50e18c4)] ?_
  decide +kernel

theorem step20678 : Forces 13 101 8 [4,1,0,0,0,3,0,7,6,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step20679 : Forces 13 101 8 [4,1,0,0,0,3,0,0,6,7,0,2] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step47416 : Forces 13 101 9 [4,1,0,0,0,3,0,0,6,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47417 : Forces 13 101 9 [4,1,8,0,0,3,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step163138 : Forces 13 101 11 [4,1,0,8,0,3,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163139 : Forces 13 101 11 [4,1,10,8,0,3,0,0,6,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862883142),(4,p 0x3262924d320e61e3148),(3,p 0x4210)] ?_
  decide +kernel

theorem step163140 : Forces 13 101 11 [4,1,0,8,10,3,0,0,6,0,7,2] [] Required := by
  refine priced 10001 [(192,p 0x19314932a94730939441c834618830c2),(385,p 0x19314932992730839439c834618828c2),(577,p 0x1931492a990730739439c824418820c2)] ?_
  decide +kernel

theorem step163141 : Forces 13 101 11 [4,1,0,8,0,3,10,0,6,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step163142 : Forces 13 101 11 [4,1,0,8,0,3,0,10,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x19314918a41524e622394834618828c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step163143 : Forces 13 101 11 [4,1,0,8,0,3,0,0,6,10,7,2] [] Required := by
  refine priced 10002 [(238,p 0x65728e626414834618830c2),(238,p 0x55324e61e394824418820c2),(953,p 0x55120e61e314824418820c2)] ?_
  decide +kernel

theorem step97306 : Forces 13 101 10 [4,1,0,8,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step163138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163139⟩, True.intro⟩, step163140⟩, True.intro⟩, step163141⟩, step163142⟩, True.intro⟩, step163143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47418 : Forces 13 101 9 [4,1,0,8,0,3,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97306
  decide +kernel

theorem step163144 : Forces 13 101 11 [4,1,0,0,8,3,0,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step163145 : Forces 13 101 11 [4,1,10,0,8,3,0,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step163146 : Forces 13 101 11 [4,1,0,10,8,3,0,0,6,0,7,2] [] Required := by
  refine priced 9999 [(556,p 0x19314932a92730939441c834618830c2),(277,p 0x19314932992730839439c834618830c2),(834,p 0xa52839ce),(1111,p 0x5294)] ?_
  decide +kernel

theorem step346789 : Forces 13 101 13 [4,1,0,0,8,3,10,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step346790 : Forces 13 101 13 [4,1,12,0,8,3,10,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step346791 : Forces 13 101 13 [4,1,0,12,8,3,10,0,6,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step346792 : Forces 13 101 13 [4,1,0,0,8,3,10,12,6,0,7,2] [] Required := by
  refine priced 10001 [(755,p 0x64c5246290294714a30f34618828c2),(188,p 0x19314914a40d24418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346793 : Forces 13 101 13 [4,1,0,0,8,3,10,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step249788 : Forces 13 101 12 [4,1,0,0,8,3,10,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step346789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346790⟩, step346791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346792⟩, True.intro⟩, step346793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163147 : Forces 13 101 11 [4,1,0,0,8,3,10,0,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step249788
  decide +kernel

theorem step163148 : Forces 13 101 11 [4,1,0,0,8,3,0,10,6,0,7,2] [] Required := by
  refine priced 10003 [(698,p 0x19314918a41528e612728f34618830c2),(58,p 0x19314918a41324e610728d24418818c2),(58,p 0x19314914a41324e610728d24418818c2),(349,p 0x64a52478e73091c318818c2)] ?_
  decide +kernel

theorem step163149 : Forces 13 101 11 [4,1,0,0,8,3,0,0,6,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2),(1667,p 0x4210)] ?_
  decide +kernel

theorem step97307 : Forces 13 101 10 [4,1,0,0,8,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step163144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163145⟩, step163146⟩, True.intro⟩, True.intro⟩, step163147⟩, step163148⟩, True.intro⟩, step163149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47419 : Forces 13 101 9 [4,1,0,0,8,3,0,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97307
  decide +kernel

theorem step163150 : Forces 13 101 11 [4,1,0,0,0,3,8,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163151 : Forces 13 101 11 [4,1,10,0,0,3,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step163152 : Forces 13 101 11 [4,1,0,10,0,3,8,0,6,0,7,2] [] Required := by
  refine priced 10003 [(714,p 0x1931492a4a0e25061e39482c518820c2),(715,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step346794 : Forces 13 101 13 [4,1,0,0,10,3,8,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step346795 : Forces 13 101 13 [4,1,12,0,10,3,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step346796 : Forces 13 101 13 [4,1,0,12,10,3,8,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step346797 : Forces 13 101 13 [4,1,0,0,10,3,8,12,6,0,7,2] [] Required := by
  refine priced 10001 [(755,p 0x64c5246290294714a30f34618828c2),(188,p 0x19314914a40d24418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step346798 : Forces 13 101 13 [4,1,0,0,10,3,8,0,6,12,7,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step249789 : Forces 13 101 12 [4,1,0,0,10,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step346794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346795⟩, step346796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step346797⟩, True.intro⟩, step346798⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163153 : Forces 13 101 11 [4,1,0,0,10,3,8,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step249789
  decide +kernel

theorem step163154 : Forces 13 101 11 [4,1,0,0,0,3,8,10,6,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163155 : Forces 13 101 11 [4,1,0,0,0,3,8,0,6,10,7,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97308 : Forces 13 101 10 [4,1,0,0,0,3,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step163150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163151⟩, step163152⟩, step163153⟩, True.intro⟩, True.intro⟩, step163154⟩, True.intro⟩, step163155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47420 : Forces 13 101 9 [4,1,0,0,0,3,8,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97308
  decide +kernel

theorem step163156 : Forces 13 101 11 [4,1,0,0,0,3,0,8,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163157 : Forces 13 101 11 [4,1,10,0,0,3,0,8,6,0,7,2] [] Required := by
  refine priced 10001 [(465,p 0x19314918a41324e62268c41862082902),(233,p 0x19314916a41324e61e68841842082102),(465,p 0x19314914a41324e61e68841842082102),(697,p 0x14a50f1ce61a2108)] ?_
  decide +kernel

theorem step163158 : Forces 13 101 11 [4,1,0,10,0,3,0,8,6,0,7,2] [] Required := by
  refine priced 17 [(1,p 0x19314918a41524e622394834618828c2),(1,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step163159 : Forces 13 101 11 [4,1,0,0,10,3,0,8,6,0,7,2] [] Required := by
  refine priced 10005 [(538,p 0x19314918a41524e612728f34618830c2),(484,p 0x19314918a41324e610728d24418820c2),(107,p 0xa52878e73091c318818c2),(161,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step163160 : Forces 13 101 11 [4,1,0,0,0,3,10,8,6,0,7,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163161 : Forces 13 101 11 [4,1,0,0,0,3,0,8,6,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97309 : Forces 13 101 10 [4,1,0,0,0,3,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step163156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163157⟩, step163158⟩, step163159⟩, True.intro⟩, step163160⟩, True.intro⟩, True.intro⟩, step163161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47421 : Forces 13 101 9 [4,1,0,0,0,3,0,8,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97309
  decide +kernel

theorem step47422 : Forces 13 101 9 [4,1,0,0,0,3,0,0,6,8,7,2] [] Required := by
  refine priced 9 [(1,p 0xaa641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step20680 : Forces 13 101 8 [4,1,0,0,0,3,0,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step47416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47417⟩, step47418⟩, step47419⟩, True.intro⟩, step47420⟩, step47421⟩, True.intro⟩, step47422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9244 : Forces 13 101 7 [4,1,0,0,0,3,0,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step20673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20674⟩, step20675⟩, step20676⟩, True.intro⟩, step20677⟩, step20678⟩, True.intro⟩, step20679⟩, step20680⟩, True.intro⟩
  decide +kernel

end Pure13L101

import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10741 : Forces 13 101 8 [1,2,0,0,5,0,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step10742 : Forces 13 101 8 [1,2,7,0,5,0,0,6,0,0,0,4] [] Required := by
  refine priced 10000 [(260,p 0xcb2c9894154c831468a41852082902),(454,p 0xcb2c96941344831468a41852082902),(325,p 0xcb2b94941344831468a41852082902),(649,p 0x32a9294913463142108),(260,p 0x195494a479a318a),(649,p 0x65525291e318c)] ?_
  decide +kernel

theorem step10743 : Forces 13 101 8 [1,2,0,7,5,0,0,6,0,0,0,4] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step23264 : Forces 13 101 9 [1,2,0,0,5,7,0,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23265 : Forces 13 101 9 [1,2,8,0,5,7,0,6,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x65964c4a0a92730839478c41862083102),(1539,p 0x195494a439ce),(769,p 0x2e5294)] ?_
  decide +kernel

theorem step23266 : Forces 13 101 9 [1,2,0,8,5,7,0,6,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23267 : Forces 13 101 9 [1,2,0,0,5,7,8,6,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23268 : Forces 13 101 9 [1,2,0,0,5,7,0,6,8,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x659314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step51984 : Forces 13 101 10 [1,2,0,0,5,7,0,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step51985 : Forces 13 101 10 [1,2,9,0,5,7,0,6,0,8,0,4] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step51986 : Forces 13 101 10 [1,2,0,9,5,7,0,6,0,8,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step51987 : Forces 13 101 10 [1,2,0,0,5,7,9,6,0,8,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step51988 : Forces 13 101 10 [1,2,0,0,5,7,0,6,9,8,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step102997 : Forces 13 101 11 [1,2,0,0,5,7,0,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step102998 : Forces 13 101 11 [1,2,10,0,5,7,0,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102999 : Forces 13 101 11 [1,2,0,10,5,7,0,6,0,8,9,4] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step103000 : Forces 13 101 11 [1,2,0,0,5,7,10,6,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103001 : Forces 13 101 11 [1,2,0,0,5,7,0,6,10,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step51989 : Forces 13 101 10 [1,2,0,0,5,7,0,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step102997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102998⟩, step102999⟩, True.intro⟩, True.intro⟩, step103000⟩, True.intro⟩, step103001⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23269 : Forces 13 101 9 [1,2,0,0,5,7,0,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step51984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51985⟩, step51986⟩, True.intro⟩, True.intro⟩, step51987⟩, True.intro⟩, step51988⟩, True.intro⟩, step51989⟩, True.intro⟩
  decide +kernel

theorem step23270 : Forces 13 101 9 [1,2,0,0,5,7,0,6,0,0,8,4] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step10744 : Forces 13 101 8 [1,2,0,0,5,7,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23265⟩, step23266⟩, True.intro⟩, True.intro⟩, step23267⟩, True.intro⟩, step23268⟩, step23269⟩, step23270⟩, True.intro⟩
  decide +kernel

theorem step23271 : Forces 13 101 9 [1,2,0,0,5,0,7,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23272 : Forces 13 101 9 [1,2,8,0,5,0,7,6,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x6595ca4a04a4e44831468a41852082902),(1,p 0x195494a4318c),(1,p 0x175494a4318c),(1,p 0xbaa4a52)] ?_
  decide +kernel

theorem step23273 : Forces 13 101 9 [1,2,0,8,5,0,7,6,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step23274 : Forces 13 101 9 [1,2,0,0,5,8,7,6,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23275 : Forces 13 101 9 [1,2,0,0,5,0,7,6,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step51990 : Forces 13 101 10 [1,2,0,0,5,0,7,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51991 : Forces 13 101 10 [1,2,9,0,5,0,7,6,0,8,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x64b5a84a523c63142108),(1053,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step51992 : Forces 13 101 10 [1,2,0,9,5,0,7,6,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step51993 : Forces 13 101 10 [1,2,0,0,5,9,7,6,0,8,0,4] [] Required := by
  refine priced 10006 [(185,p 0x3262d464c4a0624e292614929134618830c2),(371,p 0x19316a3262502d2714931134618830c2),(1111,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step51994 : Forces 13 101 10 [1,2,0,0,5,0,7,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step51995 : Forces 13 101 10 [1,2,0,0,5,0,7,6,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23276 : Forces 13 101 9 [1,2,0,0,5,0,7,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step51990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51991⟩, step51992⟩, True.intro⟩, step51993⟩, True.intro⟩, True.intro⟩, step51994⟩, True.intro⟩, step51995⟩, True.intro⟩
  decide +kernel

theorem step51996 : Forces 13 101 10 [1,2,0,0,5,0,7,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51997 : Forces 13 101 10 [1,2,9,0,5,0,7,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51998 : Forces 13 101 10 [1,2,0,9,5,0,7,6,0,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step51999 : Forces 13 101 10 [1,2,0,0,5,9,7,6,0,0,8,4] [] Required := by
  refine priced 10007 [(385,p 0x1964c4a0624e2d2614929344718838c2),(128,p 0x657292812938d1c318818c2),(1154,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step52000 : Forces 13 101 10 [1,2,0,0,5,0,7,6,9,0,8,4] [] Required := by
  refine priced 9996 [(290,p 0x19314918a40b51c992628f2c518828c2),(435,p 0x19314916a40a51c992628f2c518828c2),(289,p 0x19314916a40a51c992628d2c518828c2),(145,p 0x294a0c63091c318818c2),(145,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step103002 : Forces 13 101 11 [1,2,0,0,5,0,7,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103003 : Forces 13 101 11 [1,2,10,0,5,0,7,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103004 : Forces 13 101 11 [1,2,0,10,5,0,7,6,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step103005 : Forces 13 101 11 [1,2,0,0,5,10,7,6,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step103006 : Forces 13 101 11 [1,2,0,0,5,0,7,6,10,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step52001 : Forces 13 101 10 [1,2,0,0,5,0,7,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step103002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103003⟩, step103004⟩, True.intro⟩, step103005⟩, True.intro⟩, True.intro⟩, step103006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23277 : Forces 13 101 9 [1,2,0,0,5,0,7,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step51996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51997⟩, step51998⟩, True.intro⟩, step51999⟩, True.intro⟩, True.intro⟩, step52000⟩, step52001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10745 : Forces 13 101 8 [1,2,0,0,5,0,7,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23272⟩, step23273⟩, True.intro⟩, step23274⟩, True.intro⟩, True.intro⟩, step23275⟩, step23276⟩, step23277⟩, True.intro⟩
  decide +kernel

theorem step10746 : Forces 13 101 8 [1,2,0,0,5,0,0,6,7,0,0,4] [] Required := by
  refine priced 10002 [(236,p 0xcb2629231482ea92628f34618830c2),(40,p 0xcb2629231482ea92628d34618828c2),(236,p 0xcb2629231482a992628d34618828c2),(433,p 0xcb2629231482a990628d2c518828c2),(79,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step23278 : Forces 13 101 9 [1,2,0,0,5,0,0,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23279 : Forces 13 101 9 [1,2,8,0,5,0,0,6,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c96941544831468a41852082902),(1,p 0x2d6b1e318c),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23280 : Forces 13 101 9 [1,2,0,8,5,0,0,6,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step52002 : Forces 13 101 10 [1,2,0,0,5,8,0,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52003 : Forces 13 101 10 [1,2,9,0,5,8,0,6,0,7,0,4] [] Required := by
  refine priced 9998 [(192,p 0x3262d464c4a0a94730939478c41862083102),(577,p 0x3262d464c4a0a92730839478c41862083102),(1154,p 0x18b5894a439ce),(769,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step52004 : Forces 13 101 10 [1,2,0,9,5,8,0,6,0,7,0,4] [] Required := by
  refine priced 10003 [(217,p 0x3262d464c4a0b94730939441c83c618830c2),(435,p 0x3262d464c4a0a92730839441c834618830c2),(218,p 0x3262d464c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step52005 : Forces 13 101 10 [1,2,0,0,5,8,9,6,0,7,0,4] [] Required := by
  refine priced 10006 [(556,p 0x3262d464c4a05a4e292612929134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52006 : Forces 13 101 10 [1,2,0,0,5,8,0,6,9,7,0,4] [] Required := by
  refine priced 10003 [(667,p 0x3262d4316918b41528e612728f34618830c2),(666,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step52007 : Forces 13 101 10 [1,2,0,0,5,8,0,6,0,7,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23281 : Forces 13 101 9 [1,2,0,0,5,8,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52003⟩, step52004⟩, True.intro⟩, True.intro⟩, step52005⟩, True.intro⟩, step52006⟩, True.intro⟩, step52007⟩, True.intro⟩
  decide +kernel

theorem step52008 : Forces 13 101 10 [1,2,0,0,5,0,8,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103007 : Forces 13 101 11 [1,2,9,0,5,0,8,6,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step103008 : Forces 13 101 11 [1,2,9,10,5,0,8,6,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step103009 : Forces 13 101 11 [1,2,9,0,5,10,8,6,0,7,0,4] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94940a49c68a41852082902),(1539,p 0x3262d45494a02908)] ?_
  decide +kernel

theorem step103010 : Forces 13 101 11 [1,2,9,0,5,0,8,6,10,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step103011 : Forces 13 101 11 [1,2,9,0,5,0,8,6,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step52009 : Forces 13 101 10 [1,2,9,0,5,0,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step103007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103008⟩, True.intro⟩, step103009⟩, True.intro⟩, True.intro⟩, step103010⟩, True.intro⟩, step103011⟩, True.intro⟩
  decide +kernel

theorem step52010 : Forces 13 101 10 [1,2,0,9,5,0,8,6,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step52011 : Forces 13 101 10 [1,2,0,0,5,9,8,6,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step52012 : Forces 13 101 10 [1,2,0,0,5,0,8,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103012 : Forces 13 101 11 [1,2,0,0,5,0,8,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103013 : Forces 13 101 11 [1,2,10,0,5,0,8,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103014 : Forces 13 101 11 [1,2,0,10,5,0,8,6,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step168925 : Forces 13 101 12 [1,2,0,0,5,10,8,6,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step168926 : Forces 13 101 12 [1,2,11,0,5,10,8,6,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step168927 : Forces 13 101 12 [1,2,0,11,5,10,8,6,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step168928 : Forces 13 101 12 [1,2,0,0,5,10,8,6,11,7,9,4] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step103015 : Forces 13 101 11 [1,2,0,0,5,10,8,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step168925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168926⟩, step168927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103016 : Forces 13 101 11 [1,2,0,0,5,0,8,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52013 : Forces 13 101 10 [1,2,0,0,5,0,8,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step103012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103013⟩, step103014⟩, True.intro⟩, step103015⟩, True.intro⟩, True.intro⟩, step103016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23282 : Forces 13 101 9 [1,2,0,0,5,0,8,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step52008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52009⟩, step52010⟩, True.intro⟩, step52011⟩, True.intro⟩, True.intro⟩, step52012⟩, True.intro⟩, step52013⟩, True.intro⟩
  decide +kernel

theorem step23283 : Forces 13 101 9 [1,2,0,0,5,0,0,6,8,7,0,4] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52014 : Forces 13 101 10 [1,2,0,0,5,0,0,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52015 : Forces 13 101 10 [1,2,9,0,5,0,0,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52016 : Forces 13 101 10 [1,2,0,9,5,0,0,6,0,7,8,4] [] Required := by
  refine priced 9998 [(290,p 0xc9894154c8314418834618830c2),(435,p 0xc98941544831441882c518828c2),(145,p 0xc98941544831439882c518828c2),(144,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step103017 : Forces 13 101 11 [1,2,0,0,5,9,0,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103018 : Forces 13 101 11 [1,2,10,0,5,9,0,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103019 : Forces 13 101 11 [1,2,0,10,5,9,0,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103020 : Forces 13 101 11 [1,2,0,0,5,9,10,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step103021 : Forces 13 101 11 [1,2,0,0,5,9,0,6,10,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step52017 : Forces 13 101 10 [1,2,0,0,5,9,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step103017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103018⟩, step103019⟩, True.intro⟩, True.intro⟩, step103020⟩, True.intro⟩, step103021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52018 : Forces 13 101 10 [1,2,0,0,5,0,9,6,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step52019 : Forces 13 101 10 [1,2,0,0,5,0,0,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23284 : Forces 13 101 9 [1,2,0,0,5,0,0,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step52014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52015⟩, step52016⟩, True.intro⟩, step52017⟩, step52018⟩, True.intro⟩, step52019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10747 : Forces 13 101 8 [1,2,0,0,5,0,0,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step23278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23279⟩, step23280⟩, True.intro⟩, step23281⟩, step23282⟩, True.intro⟩, step23283⟩, True.intro⟩, step23284⟩, True.intro⟩
  decide +kernel

theorem step23285 : Forces 13 101 9 [1,2,0,0,5,0,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step23286 : Forces 13 101 9 [1,2,8,0,5,0,0,6,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step23287 : Forces 13 101 9 [1,2,0,8,5,0,0,6,0,0,7,4] [] Required := by
  refine priced 10002 [(175,p 0x32c9894154c8314418834618830c2),(351,p 0x32c9894154c831441882c518828c2),(527,p 0x32c96941344831439882c518828c2)] ?_
  decide +kernel

theorem step52020 : Forces 13 101 10 [1,2,0,0,5,8,0,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step52021 : Forces 13 101 10 [1,2,9,0,5,8,0,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52022 : Forces 13 101 10 [1,2,0,9,5,8,0,6,0,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step52023 : Forces 13 101 10 [1,2,0,0,5,8,9,6,0,0,7,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step103022 : Forces 13 101 11 [1,2,0,0,5,8,0,6,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step103023 : Forces 13 101 11 [1,2,10,0,5,8,0,6,9,0,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103024 : Forces 13 101 11 [1,2,0,10,5,8,0,6,9,0,7,4] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step103025 : Forces 13 101 11 [1,2,0,0,5,8,10,6,9,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step256419 : Forces 13 101 13 [1,2,0,0,5,8,0,6,9,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step256420 : Forces 13 101 13 [1,2,12,0,5,8,0,6,9,10,7,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step256421 : Forces 13 101 13 [1,2,0,12,5,8,0,6,9,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step256422 : Forces 13 101 13 [1,2,0,0,5,8,12,6,9,10,7,4] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step168929 : Forces 13 101 12 [1,2,0,0,5,8,0,6,9,10,7,4] [] Required := by
  refine splitGap ?_ step256419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256420⟩, step256421⟩, True.intro⟩, True.intro⟩, step256422⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103026 : Forces 13 101 11 [1,2,0,0,5,8,0,6,9,10,7,4] [] Required := by
  refine advance 10 12 ?_ step168929
  decide +kernel

theorem step52024 : Forces 13 101 10 [1,2,0,0,5,8,0,6,9,0,7,4] [] Required := by
  refine splitGap ?_ step103022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103023⟩, step103024⟩, True.intro⟩, True.intro⟩, step103025⟩, True.intro⟩, True.intro⟩, step103026⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103027 : Forces 13 101 11 [1,2,0,0,5,8,0,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103028 : Forces 13 101 11 [1,2,10,0,5,8,0,6,0,9,7,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step103029 : Forces 13 101 11 [1,2,0,10,5,8,0,6,0,9,7,4] [] Required := by
  refine priced 33 [(2,p 0x64c4a0a92730839441c834618830c2),(1,p 0x64c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step103030 : Forces 13 101 11 [1,2,0,0,5,8,10,6,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step103031 : Forces 13 101 11 [1,2,0,0,5,8,0,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52025 : Forces 13 101 10 [1,2,0,0,5,8,0,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step103027 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103028⟩, step103029⟩, True.intro⟩, True.intro⟩, step103030⟩, True.intro⟩, step103031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23288 : Forces 13 101 9 [1,2,0,0,5,8,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step52020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52021⟩, step52022⟩, True.intro⟩, True.intro⟩, step52023⟩, True.intro⟩, step52024⟩, step52025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52026 : Forces 13 101 10 [1,2,0,0,5,0,8,6,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52027 : Forces 13 101 10 [1,2,9,0,5,0,8,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52028 : Forces 13 101 10 [1,2,0,9,5,0,8,6,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step52029 : Forces 13 101 10 [1,2,0,0,5,9,8,6,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step52030 : Forces 13 101 10 [1,2,0,0,5,0,8,6,9,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step103032 : Forces 13 101 11 [1,2,0,0,5,0,8,6,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103033 : Forces 13 101 11 [1,2,10,0,5,0,8,6,0,9,7,4] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step256423 : Forces 13 101 13 [1,2,0,10,5,0,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256424 : Forces 13 101 13 [1,2,12,10,5,0,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step256425 : Forces 13 101 13 [1,2,0,10,5,12,8,6,0,9,7,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step256426 : Forces 13 101 13 [1,2,0,10,5,0,8,6,12,9,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168930 : Forces 13 101 12 [1,2,0,10,5,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step256423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256424⟩, True.intro⟩, True.intro⟩, step256425⟩, True.intro⟩, True.intro⟩, step256426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103034 : Forces 13 101 11 [1,2,0,10,5,0,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168930
  decide +kernel

theorem step256427 : Forces 13 101 13 [1,2,0,0,5,10,8,6,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step256428 : Forces 13 101 13 [1,2,12,0,5,10,8,6,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step350343 : Forces 13 101 14 [1,2,0,12,5,10,8,6,0,9,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350344 : Forces 13 101 14 [1,2,13,12,5,10,8,6,0,9,7,4] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step350345 : Forces 13 101 14 [1,2,0,12,5,10,8,6,13,9,7,4] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step256429 : Forces 13 101 13 [1,2,0,12,5,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step350343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256430 : Forces 13 101 13 [1,2,0,0,5,10,8,6,12,9,7,4] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step168931 : Forces 13 101 12 [1,2,0,0,5,10,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step256427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256428⟩, step256429⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step256430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103035 : Forces 13 101 11 [1,2,0,0,5,10,8,6,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step168931
  decide +kernel

theorem step103036 : Forces 13 101 11 [1,2,0,0,5,0,8,6,10,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step52031 : Forces 13 101 10 [1,2,0,0,5,0,8,6,0,9,7,4] [] Required := by
  refine splitGap ?_ step103032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103033⟩, step103034⟩, True.intro⟩, step103035⟩, True.intro⟩, True.intro⟩, step103036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23289 : Forces 13 101 9 [1,2,0,0,5,0,8,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step52026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52027⟩, step52028⟩, True.intro⟩, step52029⟩, True.intro⟩, True.intro⟩, step52030⟩, step52031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52032 : Forces 13 101 10 [1,2,0,0,5,0,0,6,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step52033 : Forces 13 101 10 [1,2,9,0,5,0,0,6,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step52034 : Forces 13 101 10 [1,2,0,9,5,0,0,6,8,0,7,4] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step52035 : Forces 13 101 10 [1,2,0,0,5,9,0,6,8,0,7,4] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step52036 : Forces 13 101 10 [1,2,0,0,5,0,9,6,8,0,7,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step52037 : Forces 13 101 10 [1,2,0,0,5,0,0,6,8,9,7,4] [] Required := by
  refine priced 33 [(1,p 0x2a990628d2c518828c2),(2,p 0x2a890628d2c518828c2),(1,p 0x2a890628d24418820c2)] ?_
  decide +kernel

theorem step23290 : Forces 13 101 9 [1,2,0,0,5,0,0,6,8,0,7,4] [] Required := by
  refine splitGap ?_ step52032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52033⟩, step52034⟩, True.intro⟩, step52035⟩, step52036⟩, True.intro⟩, True.intro⟩, step52037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52038 : Forces 13 101 10 [1,2,0,0,5,0,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step52039 : Forces 13 101 10 [1,2,9,0,5,0,0,6,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step103037 : Forces 13 101 11 [1,2,0,9,5,0,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step103038 : Forces 13 101 11 [1,2,10,9,5,0,0,6,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step103039 : Forces 13 101 11 [1,2,0,9,5,10,0,6,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step256431 : Forces 13 101 13 [1,2,0,9,5,0,10,6,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step256432 : Forces 13 101 13 [1,2,12,9,5,0,10,6,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step350346 : Forces 13 101 14 [1,2,0,9,5,12,10,6,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350347 : Forces 13 101 14 [1,2,13,9,5,12,10,6,0,8,7,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350348 : Forces 13 101 14 [1,2,0,9,5,12,10,6,13,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step256433 : Forces 13 101 13 [1,2,0,9,5,12,10,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step350346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step256434 : Forces 13 101 13 [1,2,0,9,5,0,10,6,12,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step168932 : Forces 13 101 12 [1,2,0,9,5,0,10,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step256431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step256432⟩, True.intro⟩, True.intro⟩, step256433⟩, True.intro⟩, True.intro⟩, step256434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103040 : Forces 13 101 11 [1,2,0,9,5,0,10,6,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step168932
  decide +kernel

theorem step103041 : Forces 13 101 11 [1,2,0,9,5,0,0,6,10,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x134c831439882c518828c2)] ?_
  decide +kernel

theorem step52040 : Forces 13 101 10 [1,2,0,9,5,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step103037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103038⟩, True.intro⟩, True.intro⟩, step103039⟩, step103040⟩, True.intro⟩, step103041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103042 : Forces 13 101 11 [1,2,0,0,5,9,0,6,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step103043 : Forces 13 101 11 [1,2,10,0,5,9,0,6,0,8,7,4] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step103044 : Forces 13 101 11 [1,2,0,10,5,9,0,6,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step103045 : Forces 13 101 11 [1,2,0,0,5,9,10,6,0,8,7,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step103046 : Forces 13 101 11 [1,2,0,0,5,9,0,6,10,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step52041 : Forces 13 101 10 [1,2,0,0,5,9,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step103042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103043⟩, step103044⟩, True.intro⟩, True.intro⟩, step103045⟩, True.intro⟩, step103046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52042 : Forces 13 101 10 [1,2,0,0,5,0,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step52043 : Forces 13 101 10 [1,2,0,0,5,0,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23291 : Forces 13 101 9 [1,2,0,0,5,0,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step52038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52039⟩, step52040⟩, True.intro⟩, step52041⟩, step52042⟩, True.intro⟩, step52043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10748 : Forces 13 101 8 [1,2,0,0,5,0,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step23285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23286⟩, step23287⟩, True.intro⟩, step23288⟩, step23289⟩, True.intro⟩, step23290⟩, step23291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4307 : Forces 13 101 7 [1,2,0,0,5,0,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step10741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10742⟩, step10743⟩, True.intro⟩, step10744⟩, step10745⟩, True.intro⟩, step10746⟩, step10747⟩, step10748⟩, True.intro⟩
  decide +kernel

theorem step10749 : Forces 13 101 8 [1,2,0,0,5,0,0,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10750 : Forces 13 101 8 [1,2,7,0,5,0,0,0,6,0,0,4] [] Required := by
  refine priced 10000 [(278,p 0xcb262925d34c831468a41852082902),(555,p 0xcb262925534c831468a41852082902),(278,p 0xcb2629255344731468a41852082902),(278,p 0x65729492279a318a),(1111,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step10751 : Forces 13 101 8 [1,2,0,7,5,0,0,0,6,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0xcb262926534c831439882c518828c2),(278,p 0xcb2629255344731439882c518828c2),(556,p 0x19294a1e318c)] ?_
  decide +kernel

end Pure13L101

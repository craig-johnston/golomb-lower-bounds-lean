import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21499 : Forces 13 101 8 [4,0,0,0,0,1,0,0,6,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step48916 : Forces 13 101 9 [4,7,0,0,0,1,0,0,6,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99606 : Forces 13 101 10 [4,7,8,0,0,1,0,0,6,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99607 : Forces 13 101 10 [4,7,8,9,0,1,0,0,6,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99608 : Forces 13 101 10 [4,7,8,0,9,1,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x19314932992730939478c41862082102),(666,p 0x64c5249a241cc1ce51a2106)] ?_
  decide +kernel

theorem step99609 : Forces 13 101 10 [4,7,8,0,0,1,9,0,6,0,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step99610 : Forces 13 101 10 [4,7,8,0,0,1,0,9,6,0,3,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step99611 : Forces 13 101 10 [4,7,8,0,0,1,0,0,6,9,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step48917 : Forces 13 101 9 [4,7,8,0,0,1,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step99606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99607⟩, step99608⟩, True.intro⟩, step99609⟩, step99610⟩, True.intro⟩, step99611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48918 : Forces 13 101 9 [4,7,0,8,0,1,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48919 : Forces 13 101 9 [4,7,0,0,8,1,0,0,6,0,3,2] [] Required := by
  refine priced 9997 [(588,p 0x32629265528e612728f34618830c2),(588,p 0x3262924d120e60e728d24318818c2),(589,p 0x18c6)] ?_
  decide +kernel

theorem step48920 : Forces 13 101 9 [4,7,0,0,0,1,8,0,6,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x32629254941c4a0c44f34418820c2),(1,p 0x32629254941c4a0c44f24418820c2),(4,p 0x3262924c941c4a0c3cd24418820c2),(2,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step48921 : Forces 13 101 9 [4,7,0,0,0,1,0,8,6,0,3,2] [] Required := by
  refine priced 10003 [(233,p 0x32629231482a51cc4cf34618830c2),(697,p 0x32629231482649cc44d34418820c2),(233,p 0x32529229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step48922 : Forces 13 101 9 [4,7,0,0,0,1,0,0,6,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step21500 : Forces 13 101 8 [4,7,0,0,0,1,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step48916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48917⟩, step48918⟩, step48919⟩, True.intro⟩, step48920⟩, step48921⟩, True.intro⟩, step48922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21501 : Forces 13 101 8 [4,0,7,0,0,1,0,0,6,0,3,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524ba649cc44d1883122082),(357,p 0x64c5249a649cc3cd1883122082),(358,p 0x64c5249a241cc3cd10830e1882)] ?_
  decide +kernel

theorem step21502 : Forces 13 101 8 [4,0,0,7,0,1,0,0,6,0,3,2] [] Required := by
  refine priced 10003 [(65,p 0x64c524ca649cc44829069a2882),(130,p 0x64c524ca649cc4482906962082),(130,p 0x64c524ca649cc3c72906962082),(130,p 0x64c524ca649cc3c72906922082),(649,p 0x64c524aa649cc3c72905922082),(65,p 0x64c524aa649cc3462905922082),(130,p 0x64c524aa239cc3462905922082)] ?_
  decide +kernel

theorem step21503 : Forces 13 101 8 [4,0,0,0,7,1,0,0,6,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x64c524ca649cc24e51e69a2082),(666,p 0x64c5249a241cc1ce51a48e1882),(667,p 0xe1084)] ?_
  decide +kernel

theorem step21504 : Forces 13 101 8 [4,0,0,0,0,1,7,0,6,0,3,2] [] Required := by
  refine priced 9997 [(222,p 0x64c524c98838c4189a279e3082),(111,p 0x64c524992838941879a4922082),(889,p 0x64c524992838841879a4922082),(111,p 0x64c524992838841879a48e1882),(334,p 0x10840629438a1082),(111,p 0xe1084)] ?_
  decide +kernel

theorem step21505 : Forces 13 101 8 [4,0,0,0,0,1,0,7,6,0,3,2] [] Required := by
  refine priced 9997 [(238,p 0x64c524629064c3989a269a3082),(119,p 0x64c52462904c939899e69a3082),(595,p 0x64c52462904c939889a6922082),(953,p 0xe1084)] ?_
  decide +kernel

theorem step21506 : Forces 13 101 8 [4,0,0,0,0,1,0,0,6,7,3,2] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step10115 : Forces 13 101 7 [4,0,0,0,0,1,0,0,6,0,3,2] [] Required := by
  refine splitGap ?_ step21499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21500⟩, step21501⟩, step21502⟩, step21503⟩, True.intro⟩, step21504⟩, step21505⟩, True.intro⟩, step21506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10116 : Forces 13 101 7 [4,0,0,0,0,1,0,0,0,6,3,2] [] Required := by
  refine priced 10000 [(153,p 0x65964c3989a279a3082),(51,p 0x65944839889e6922082),(51,p 0x65744839889e6922082),(51,p 0x65744839879a6922082),(867,p 0x65744839879a4922082),(205,p 0x4d13c739869248e1882),(765,p 0x113c739869238a1082)] ?_
  decide +kernel

theorem step1414 : Forces 13 101 5 [0,4,0,0,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(444,p 0x196594c939889e68c3109),(223,p 0x196574c939889a4883109),(222,p 0x196534c839879a4883109),(444,p 0x195d344839879a4883107),(223,p 0x194d34473986923863107),(444,p 0x5),(3556,p 0x3)] ?_
  decide +kernel

theorem step1415 : Forces 13 101 5 [0,0,4,0,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x196554c939889a3106249),(1,p 0x194d33c739869221061c7)] ?_
  decide +kernel

theorem step1416 : Forces 13 101 5 [0,0,0,4,0,1,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(161,p 0x1965954a398890520d34d),(323,p 0x1965954a398890520d349),(161,p 0x196554c839878e5209249),(161,p 0x196534c839878c5209249),(162,p 0x1965344839878c5209249),(161,p 0x1965344839868c5209249),(161,p 0x1955344839868c5209249),(807,p 0x143)] ?_
  decide +kernel

theorem step1417 : Forces 13 101 5 [0,0,0,0,4,1,0,0,0,0,3,2] [] Required := by
  refine collision 4 6 10 12 5 ?_
  decide +kernel

theorem step1418 : Forces 13 101 5 [0,0,0,0,0,1,4,0,0,0,3,2] [] Required := by
  refine collision 5 7 10 12 5 ?_
  decide +kernel

theorem step1419 : Forces 13 101 5 [0,0,0,0,0,1,0,4,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x1964c4a0992731134d249),(834,p 0x194c94a0890730d3491c7),(1666,p 0x143)] ?_
  decide +kernel

theorem step1420 : Forces 13 101 5 [0,0,0,0,0,1,0,0,4,0,3,2] [] Required := by
  refine priced 10005 [(308,p 0x1931493299273133cd34d),(77,p 0x19314932992731134d349),(461,p 0x1931492a992730f349249),(462,p 0x19314926990730f349247),(25,p 0x1931492678e730d2471c7),(129,p 0x1729492678e730d2471c7),(615,p 0x143)] ?_
  decide +kernel

theorem step1421 : Forces 13 101 5 [0,0,0,0,0,1,0,0,0,4,3,2] [] Required := by
  refine priced 6 [(1,p 0xcaa8907311349249)] ?_
  decide +kernel

end Pure13L101
